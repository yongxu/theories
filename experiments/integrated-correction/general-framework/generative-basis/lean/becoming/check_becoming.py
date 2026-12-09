#!/usr/bin/env python3
"""One checker for the Becoming package: the formal core.

The package names modules by path (`Becoming/Frame.lean` is `Becoming.Frame`); other
modules are found by file name under the Lean root. The checker resolves the import
closure, requires every inherited module's current bytes to match a passed receipt,
compiles the closure in dependency order with the pinned Lean toolchain and audits the axioms of
every source declaration. Receipt checks, including the source scanner, stay active under Python -O.

The core is pure: its import closure is exactly the foundation, the core modules and the
instance and application ring, which no core module but the root `Becoming` imports;
every source declaration in that closure has an empty axiom report, and the closure
compiles from Lean's prelude alone (the foundation's `import Std` line is removed for
that run). The constants Lean generates in the closure are audited as well: the only
ones depending on an axiom are the injectivity lemmas of constructors with fields
(`injEq`), on `propext`, which no source declaration uses; the receipt lists them.
Since the F3 sweep (19 October 2026) the package has no bridge and no periphery join: the core states
the content of every periphery module that was in the run (`SUPERSEDED`), and the bridge and join
files are in `lean/history/becoming/` with their bytes, checked by the receipts before the sweep. A
superseded module keeps its bytes, stays out of the run (the run asserts that nothing compiled here
imports it), and the receipt records its sha256 and the core modules stating it. The checker still
checks a bridge (`BRIDGE`: modules importing existing modules to show that their interfaces are the
core's, with empty axiom reports and their own constants audited) or periphery joins
(`PERIPHERY_JOINS`: declarations carrying only the axioms they inherit), were one added.
The declaration scanner reads every declaration outside comments and strings, at any
indentation and with any modifiers; private declarations and unnamed instances, which cannot
be audited by name, are listed in the receipt (`not_audited_by_name`) and, in the core closure
(and a bridge, were there one), covered by the environment audits. An inherited module is recorded with the
passed receipts that map its name or path to its current sha256 (`inherited_receipts`).

Lean is `LEAN` if set, else what `elan which lean` finds in this folder, else elan's default
path. The version must match `lean-toolchain`, and the binary's sha256 is
recorded and keyed. `BECOMING_OUT=<dir>` writes the run folder and the receipt under that
directory and leaves the repository untouched; `BECOMING_LEAN_CACHE` moves the cache.
Spine names that contain a word of exchange (cost, charge, credit and the like) are listed
in the receipt as `market_names`, apart from a few scientific terms; they do not fail the run.

A Lean step whose inputs match a step that passed, in an earlier run or earlier in this one (a
compile from the prelude whose inputs are its module's), is not run again: its outputs and log come
from a cache shared by runs and worktrees (`step_key`). Its inputs include the runner (`RUNNER`, the
receipt's `runner_sha256`): a digest of the code that finds Lean, makes and writes a step's arguments,
drivers and files, runs it and keeps its outputs, read without comments, docstrings or layout, so a
change to what a step runs changes every key. Each entry names the runner that wrote it, and only an
entry this runner wrote is reused here. The
receipt lists which steps ran and which were reused, with the run each came from and
each step's key. `BECOMING_FRESH=1` runs every step; `LEAN_TIMEOUT` sets the seconds
allowed for each Lean run. Steps run concurrently (`BECOMING_JOBS` at once, by default half
the cores; 1 runs them one at a time), each once the compiles of the modules it imports have
passed; the receipt lists them in the order of a one-at-a-time run. A step not in the cache
runs under its key's lock, so a second run wanting the same step at the same time waits and then
reuses it, and every Lean process of this checker, `check_fallible_inquiry.py` and `scratch_build.py`
takes one of the machine's `BECOMING_LEAN_SLOTS` (by default the number of cores) for as long as it
runs. The holder of a step's lock touches its file at least every ten seconds, and a run waiting for
the lock goes on without it only when the file has gone untouched for two minutes (its holder stopped
or gone); a wait for a slot ends only when one is free or the run stops, noted on stderr every five
minutes. The receipt keeps each step's seconds (`lean_steps.seconds`, the wait for a slot not counted)
and the Lean part's wall time.

The run folder keeps the receipt, the drivers and logs of the steps that ran, and a copy
of each source and checker file that `main` does not hold byte for byte. A file `main`
holds is named by the receipt's `source_commit` and its sha256; a reused step's log stays
in the cache under its key.
"""
import argparse
import ast
from collections import namedtuple
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager, nullcontext
from datetime import datetime, timezone
import fcntl
import functools
import hashlib
import inspect
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import threading
import time
import tokenize

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
if str(LEAN_ROOT) not in sys.path:
    sys.path.insert(0, str(LEAN_ROOT))
import audit_support  # noqa: E402

# The foundation the core builds on: three modules, checked with the core and not counted in it, in
# no layer (08 §3).
FOUNDATION = ["GenerativeCore", "InquirySufficiency", "RelationalRenewal"]
# L0 closed relational Core Kernel I (9 Init-only modules: GenerativeCore, Prelude, CoreHelpers, and Becoming.Kernel.*).
KERNEL = [
    "GenerativeCore",
    "Becoming.Prelude",
    "Becoming.CoreHelpers",
    "Becoming.Kernel.Modal",
    "Becoming.Kernel.PredicateIteration",
    "Becoming.Kernel.DissipativeOpen",
    "Becoming.Kernel.Enriched",
    "Becoming.Kernel.Diagonal",
    "Becoming.Kernel.FiniteCounting",
]
# The core: the root `Becoming` and its three layers. L0 is the base, `Becoming.World` (the one
# unfolding's records, a world being a run of the frame) with every module of the package it
# imports; then L1 and L2. With the foundation's `import Std` removed, the core compiles from the
# prelude alone. Compile order comes from the imports.
CORE = ["Becoming.Grammar", "Becoming.GrammarWitnesses", "Becoming.GrammarReadings", "Becoming.GrammarMap", "Becoming.GrammarMapWitnesses", "Becoming.GrammarTesting", "Becoming.GrammarCandidates", "Becoming.MapInstances", "Becoming.MapRegions", "Becoming.Prelude", "Becoming.LegacyPrelude", "Becoming.CoreHelpers", "Becoming.GrammarLaws", "Becoming.Kernel.Modal", "Becoming.Kernel.PredicateIteration", "Becoming.Kernel.DissipativeOpen", "Becoming.DissipativeOpenWitnesses", "Becoming.Kernel.Enriched", "Becoming.Kernel.Diagonal", "Becoming.Kernel.FiniteCounting", "Becoming.PinwheelTwoThree", "Becoming.GrammarConditionals", "Becoming.CommonResponse", "Becoming.CommonResponseWitnesses", "Becoming.GrammarTransport", "Becoming.ShownOrder", "Becoming.World", "Becoming.Witnesses", "Becoming.Frame", "Becoming.Laws", "Becoming.Labelled", "Becoming.Inquiry", "Becoming.Derivation", "Becoming.ClassifiedBeliefProcesses", "Becoming.MoveOutcomeProcesses", "Becoming.Recurrence", "Becoming.Diagonal", "Becoming.Context", "Becoming.ContextArrivalTraces", "Becoming.Quantum", "Becoming.Renewal", "Becoming.Dependence",
        "Becoming.Restoration", "Becoming.Horizon", "Becoming.Joint", "Becoming.Experiment", "Becoming.Mechanism", "Becoming.Unfolding", "Becoming.Irreversibility", "Becoming.LawAlongRun", "Becoming.Histories", "Becoming.Branching", "Becoming.Listing", "Becoming.Stuttering", "Becoming.Reordering", "Becoming.IdleRemoval", "Becoming.OneEndWhateverOrder", "Becoming.OrderNormal", "Becoming.OneStep", "Becoming.Weighted", "Becoming.Transmission", "Becoming.Succession", "Becoming.Attraction",
        "Becoming.SurvivingDraws", "Becoming.UnseenOnAverage", "Becoming.FreeMass", "Becoming.SeekingOffSupport", "Becoming.VotedElimination",
        "Becoming.Substitution",
        "Becoming.Arising", "Becoming.Flow", "Becoming.LevelsRelated", "Becoming.Stock", "Becoming.Change", "Becoming.Population",
        "Becoming.Identity", "Becoming.Persistence", "Becoming.ContinuedClasses", "Becoming.RelationalIdentity", "Becoming.WorldRepresentation", "Becoming.ProcessRepresentation", "Becoming.Wholes", "Becoming.Dissipation", "Becoming.Locality",
        "Becoming.Seeking", "Becoming.Roles", "Becoming.LabelledRoles",
        "Becoming.Reserve", "Becoming.Evolution", "Becoming.Capture", "Becoming.SelectionTerm", "Becoming.Reproduction", "Becoming.SelectionLevels", "Becoming.GroupEnding", "Becoming.RootForms", "Becoming.RootForms.Occurrences", "Becoming.RootForms.Processes", "Becoming.RootForms.Persistence", "Becoming.RootForms.Connected", "Becoming.RootForms.BoundariesAndCensus", "Becoming.Founding", "Becoming.Drift", "Becoming.Space",
        "Becoming.Premises", "Becoming.Sampling", "Becoming.Tower",
        "Becoming.Openness", "Becoming.Decidedness", "Becoming.Refinement", "Becoming.ControlKernel", "Becoming.ObservedControl", "Becoming.RisingIteration", "Becoming.CensusTable", "Becoming.Counting", "Becoming.Standing", "Becoming.Resolution", "Becoming.Amounts", "Becoming.LeastLoss", "Becoming.WholeAmounts", "Becoming.InAmounts", "Becoming.Entropy", "Becoming.SelectionPace", "Becoming.Units", "Becoming.Imbalance", "Becoming.Continuity", "Becoming.GaleNetwork",
        "Becoming.Continuation", "Becoming.RenewalFlow", "Becoming.Admission", "Becoming.Exclusion", "Becoming.Exhaustion",
        "Becoming.Regions", "Becoming.EventualWidening", "Becoming.ReachableRanges", "Becoming.HeldPossible", "Becoming.Tasks", "Becoming.CausalGrowth", "Becoming.Presence", "Becoming.ReorderingGrowth", "Becoming.FreeEnergyGuarantees", "Becoming.Blanket", "Becoming.BlanketWeights", "Becoming.BlanketCouplings", "Becoming.LumpedSeeking", "Becoming.FreeEnergyCounting", "Becoming.ModelStatements", "Becoming.Growth", "Becoming.Retaining", "Becoming.OwnWidening", "Becoming.Clearing", "Becoming.Extension",
        "Becoming.Metaethics", "Becoming.Lifting", "Becoming.Ranking", "Becoming.ActiveReading", "Becoming.LossMatching", "Becoming.StrictTransport", "Becoming.MatchedCourses",
        "Becoming.Correspondence", "Becoming.Descent", "Becoming.Standpoints", "Becoming.ListingRefutations",
        "Becoming.EvaluativeIndependence", "Becoming.Significance", "Becoming.ValuationFrames", "Becoming.RelativePosition", "Becoming.PositionTerms", "Becoming.Interdependence", "Becoming.Feeding", "Becoming.Feedback", "Becoming.BoundedSignificance", "Becoming.Cuts", "Becoming.EdgeClosure", "Becoming.Testing", "Becoming.Runaway", "Becoming.Response", "Becoming.TimedResponse", "Becoming.Latency", "Becoming.Centers", "Becoming.Counterfactual", "Becoming.Regrouping", "Becoming.Selection", "Becoming.SelectionGap", "Becoming.SelectionReach", "Becoming.DrawnBeyond", "Becoming.JointDraw", "Becoming.Optimum.Base", "Becoming.Optimum.Exchange", "Becoming.Optimum.MultiTaker", "Becoming.Optimum.LevelsAndCourses", "Becoming.Optimum.Horizon", "Becoming.Optimum.StandingLaws", "Becoming.Optimum", "Becoming.OptimumSeason", "Becoming.CoupledDrawers", "Becoming.SelectionPool", "Becoming.SampledSelection", "Becoming.PoolResponse", "Becoming.Training", "Becoming.PoolCourse", "Becoming.Rejoining", "Becoming.Learning", "Becoming.Unread", "Becoming.Cascade", "Becoming.ReachedCascade", "Becoming.RevisionRoutes", "Becoming.ReadStages", "Becoming.PropositionIdentity", "Becoming.Withholding", "Becoming.LoopReturn", "Becoming.Pace", "Becoming.RuleCapture", "Becoming.ClosedCapture", "Becoming.RuleShaping", "Becoming.ChoiceCountCapture", "Becoming.DrawnShaping", "Becoming.DrawnReplacement", "Becoming.ReadInTime", "Becoming.PoolFromCourse", "Becoming.PatternPassing", "Becoming.JointKeeping", "Becoming.KeepableStep", "Becoming.Undecided", "Becoming.UnitMatchings", "Becoming.UnreadStandings", "Becoming.Junctures", "Becoming.Commuting", "Becoming.WeightedCommuting", "Becoming.Tolerance", "Becoming.Revision", "Becoming.Contacts", "Becoming.RegroupingSelection", "Becoming.ReferencePlan", "Becoming.ContinuingRevision", "Becoming.Description", "Becoming.Identification", "Becoming.Learnable", "Becoming.Assurance", "Becoming.AssurancePlans", "Becoming.Integers", "Becoming.Segmentation", "Becoming.Readout", "Becoming.SummaryFutures", "Becoming.Dephasing", "Becoming.ProjectedLaws", "Becoming.JointPhase", "Becoming.Gated", "Becoming.Viability", "Becoming.Keeping", "Becoming.ReflexivePrediction", "Becoming.Ideals", "Becoming.ContingentPlans", "Becoming.Actuation", "Becoming.TreeSearch", "Becoming.FaultEnvelopes", "Becoming.Transactions", "Becoming.Reconfiguration", "Becoming.PooledEnvelopes", "Becoming.WitnessRefinement", "Becoming.WitnessRefinementRuns", "Becoming.ChanceFloors", "Becoming.IntegerOrder", "Becoming.Acceptance", "Becoming.Countdown", "Becoming.Lasting", "Becoming.Copying", "Becoming.Retrodiction", "Becoming.CrossSituational", "Becoming.SharedCodes", "Becoming.CountedCodes", "Becoming.Likeness", "Becoming.Distinguishing", "Becoming.JointPlans", "Becoming.Composition", "Becoming.Joining", "Becoming.Granularity", "Becoming.HistoryLanguages", "Becoming.HistoryIdeals", "Becoming.HistoryIdealsTraces", "Becoming.Verification", "Becoming.Presentations", "Becoming.Carriers", "Becoming.BranchingCorrespondence", "Becoming.JointCorrespondence", "Becoming.ListFootprints", "Becoming.Fragments", "Becoming.LocalUnits", "Becoming.JoiningContexts", "Becoming.JoiningCodes", "Becoming.JoiningRoles", "Becoming.Postponement", "Becoming.Boundaries", "Becoming.ConveyanceBoundaries", "Becoming.BalanceRegions", "Becoming.SelectionShift", "Becoming.LineageRegions", "Becoming.LineageRegimes", "Becoming.LineageDrawdown", "Becoming.WindowedWaiting", "Becoming.PairSelection", "Becoming.PairFlow", "Becoming.PairChance", "Becoming.Weightings", "Becoming.Novelty", "Becoming.Reading", "Becoming.ExchangePremises", "Becoming.OverExchange", "Becoming.Readings", "Becoming.MoveFormation", "Becoming.Sensitivity", "Becoming.Tail", "Becoming.Courses", "Becoming.Parting", "Becoming.Onward", "Becoming.Typicality", "Becoming.ConditionalWeights", "Becoming.Situations", "Becoming.Propagation", "Becoming.Regulation", "Becoming.ReadingSchedule", "Becoming.BandRest", "Becoming.RegimeMargin", "Becoming.RunTurns", "Becoming.DrawHistory", "Becoming.SetPointOptimum", "Becoming.Loops", "Becoming.Remainder", "Becoming.Routes", "Becoming.Closing", "Becoming.Thresholds", "Becoming.Observation", "Becoming.LevelCoupling", "Becoming.Interleavings", "Becoming.CensusCounts", "Becoming.CensusBinding", "Becoming.Frequency", "Becoming.MutualDependence", "Becoming.Gain", "Becoming.KeepingWidening", "Becoming.WideningOnTheMap", "Becoming.Gluing", "Becoming.Relevance", "Becoming.Lexical", "Becoming.Frontier", "Becoming.FrontierFrames", "Becoming.FrontierWorlds", "Becoming.Direction", "Becoming.ScoreRepresentation", "Becoming.Alternatives", "Becoming.Bundles", "Becoming.ActivationCapacity", "Becoming.Narrowing", "Becoming.NarrowingRuns", "Becoming.ReadingLoop", "Becoming.RevisionPlans", "Becoming.HeldForReading", "Becoming.ListingValuation", "Becoming.SecuredContent", "Becoming.ProfileReach", "Becoming.RenewalBound", "Becoming.Handoff", "Becoming.RuleHandoff", "Becoming.Runs", "Becoming.CourseWorlds", "Becoming.LearnableRuns", "Becoming.PartialReadout", "Becoming.CodeAcquisition", "Becoming.RouteFormation", "Becoming.LearnedGrouping", "Becoming.Unrolling", "Becoming.Labels", "Becoming.ParityReadings", "Becoming.FinerTraces", "Becoming.HistorySums", "Becoming.FormedLoops", "Becoming.AttractionRuns", "Becoming.ContactCourses", "Becoming.ContextualRuns", "Becoming.ContinuingRuns", "Becoming.CopyCourses", "Becoming.CounterfactualRuns", "Becoming.CouplingTraces", "Becoming.CourseRoles", "Becoming.HorizonWebs", "Becoming.IdentificationRuns", "Becoming.LastingRuns", "Becoming.LearningRuns", "Becoming.ListedWebs", "Becoming.ReferencePlanTraces", "Becoming.RouteTraces", "Becoming.SeekingRuns", "Becoming.Enough", "Becoming.Settling", "Becoming.LastChange", "Becoming.LimitVerification", "Becoming.SelectionRuns", "Becoming.SensitivityWebs", "Becoming.SituationTraces", "Becoming.StrengthFlows", "Becoming.TypicalRuns", "Becoming.WeightedTraces", "Becoming.GrammarCourse", "Becoming.GrammarRegularity", "Becoming.GrammarScope", "Becoming.GrammarCases", "Becoming.PremiseWitnesses", "Becoming.RoutesToC", "Becoming.BeyondCoupling", "Becoming.FlowCenters", "Becoming.PersistingChoices", "Becoming.OwnClass", "Becoming.ReadingsPersist", "Becoming.ConditionInTime", "Becoming.FromTheDynamics", "Becoming.ReadingsSpread", "Becoming.ReadOffInTime", "Becoming.TurningInTime", "Becoming.LevelAlone", "Becoming.WayUnderARule", "Becoming.LineOnAStock", "Becoming.WayOfUnits", "Becoming.LineOnAStockCases", "Becoming.PremisesTogether", "Becoming.GrammarCrossing", "Becoming.GrammarPath", "Becoming.GuardedStep", "Becoming.SignificanceStatements", "Becoming.AdaptiveLoops", "Becoming.PacedStock", "Becoming.MultiScaleViability", "Becoming.OpenComposition", "Becoming.PolyComposition", "Becoming.CausalAbstraction", "Becoming.ActiveInquiryLoop", "Becoming.TransformativeViability", "Becoming.StockFlowBridge", "Becoming.EndogenousTurning", "Becoming.UnifiedDrawdown", "Becoming.EvolutionaryDrawdown", "Becoming.ScopeDynamics", "Becoming.EndogenousOrder", "Becoming.AlignmentSpine", "Becoming.LockedReserve", "Becoming.LockedReserveCases", "Becoming.SpineLockedReserve", "Becoming.MasterSpine", "Becoming.RelSpan", "Becoming.RelSpanWitnesses", "Becoming.OplaxHistory", "Becoming.DoubleKernel", "Becoming.EndogenousEmergence", "Becoming.EndogenousDetectionRace", "Becoming.OpenEndedComposition", "Becoming.PremiseRecognition", "Becoming.PerformativeRecognition", "Becoming.CausalConeDownstream", "Becoming.HandoffOptionEntry", "Becoming.SeamLoop", "Becoming.SeamLoopSwitchoverBridge", "Becoming.EndogenousHeadroomDP", "Becoming.PulseSiteCapDiscovery", "Becoming.AffectedPartyVerification", "Becoming.DynamicSiteCapDiscovery", "Becoming.DownstreamConcernAndMediatedReturn", "Becoming.EvaluativeBridge", "Becoming.MultiScaleTowerBridge", "Becoming.LaxChain", "Becoming.LaxChainWitness", "Becoming.OplaxHistoryBridges", "Becoming.PolyCompositionCore", "Becoming.OpenLaxComposition", "Becoming.SealedLaxComposition", "Becoming.StridedLaxComposition", "Becoming.LaxCoarsening", "Becoming.StrideTube", "Becoming.OpenEndedTransformBridge", "Becoming.UnifiedDrawdownBridges", "Becoming.RecognitionRaceBridges", "Becoming.StrainWorldConeBridge", "Becoming.DownstreamFirewall", "Becoming.CausalConeScopeBridge", "Becoming.StrainWorldCore", "Becoming.PaceCore", "Becoming.LumpingCore", "Becoming.WayStepCore", "Becoming.StockFlowCore", "Becoming.SelectionPoolCore", "Becoming.DeadlineCore", "Becoming.ExtensionOverExchange", "Becoming.SelectionHorizon", "Becoming.RuinAndTime", "Becoming.JudgingTogether", "Becoming.ArrowAggregation", "Becoming.Reversal", "Becoming.Measure", "Becoming.PairForgiveness", "Becoming.PassingOn", "Becoming.Soundness", "Becoming.FiniteCycles", "Becoming.WhatLasts", "Becoming.CensusFirewall", "Becoming.RecordExtension", "Becoming.EventualWideningInstances", "Becoming.ComparingCourses", "Becoming.WideningOrder", "Becoming.OpeningCarrier", "Becoming.ReadingAge", "Becoming.FixedShareReading", "Becoming.ReadingNoise", "Becoming.ReadingWindow", "Becoming.RenewalOpening", "Becoming.RuleAndWeighing", "Becoming.FormedKinds", "Becoming.DivisionAcrossConditions", "Becoming.StandpointReports", "Becoming.NamesLostInATotal", "Becoming.TwoCycles", "Becoming.DeliveryThroughBranches", "Becoming.LobFrame", "Becoming.LobDerivability", "Becoming.ModalAgents", "Becoming.StrategyProof", "Becoming.RightsAndUnanimity", "Becoming.ScaleTypes", "Becoming.LevelComparability", "Becoming.PooledShares", "Becoming.PooledSelection", "Becoming.Unilateral", "Becoming.Equilibria", "Becoming.RequisiteVariety", "Becoming.ShareMixing", "Becoming.Hysteresis", "Becoming.Correlation", "Becoming.WebEnsembles", "Becoming.OpenGames", "Becoming.OpenGamesOneShot", "Becoming.PerfectInTurn", "Becoming.RobustReading", "Becoming.ShortDescriptions", "Becoming.LinearGluing", "Becoming.FieldElimination", "Becoming.LinearGluingCases", "Becoming.CircleAggregation", "Becoming.ConleySplit", "Becoming.NoFreeSearch", "Becoming.FamilyLaxViability", "Becoming.InternalModel", "Becoming.ConleyResolution", "Becoming.TreeThreshold", "Becoming.GridFixedPoint", "Becoming.DescriptionComplexity", "Becoming.WholeFlows", "Becoming.InternalModelSufficiency", "Becoming.ConleyListed", "Becoming.TreeSubcritical", "Becoming.GridSperner", "Becoming.DescriptionPairing", "Becoming.UnreadUnderExchange", "Becoming.LeftOfRenewal", "Becoming.HaltingGap", "Becoming.SchemeFamily", "Becoming.SchemeUniversal", "Becoming.WebSubcritical", "Becoming.TreeWeb", "Becoming.TurnsBothWays", "Becoming.PerfectStopping", "Becoming.RingTurns", "Becoming.CascadeError", "Becoming.AnsweredBreach", "Becoming.ExcessElsewhere", "Becoming.BalancedRuin", "Becoming.PooledDraws", "Becoming.KeptAllAlong", "Becoming.ListedReadings",
        "Becoming.MovingWholes", "Becoming.JoinedInTime", "Becoming.WholesLasting", "Becoming.WholesLastingChecks",
        "Becoming.FoundedWholes", "Becoming.FoundedWholesEnding", "Becoming.NeededParts", "Becoming.FoundedWholesCases",
        "Becoming.FoundedWholesLimits", "Becoming.UnitsOfSelection", "Becoming.GroupMixing", "Becoming.GroupReturns",
        "Becoming.NormalEquations", "Becoming.CovariationUnits", "Becoming.SampledGenerations", "Becoming.SampledFixation",
        "Becoming.LineageInflow", "Becoming.LineageInflowCases", "Becoming.SelectionPaceCarriers", "Becoming.StepsAhead",
        "Becoming.ReadingsSelected", "Becoming.CatalyticDiagonal", "Becoming.CatalyticBlockViability",
        "Becoming.PassThroughDiscovery", "Becoming.FinitePrefixFirewall",
        "Becoming.CatalyticOpenComposition", "Becoming.OpenSiteCapDiscovery",
        "Becoming"]
# The instance and applications ring (R35b, 20 October 2026). Instances read general laws of the core
# on one named carrier (the Changes, place/transition nets, rooms tested by a window, readers by where
# they are rebuilt from, rules of entry by where they are taught from); applications (`APPLICATIONS`)
# are imported by no instance and by no core module but the root. Both are held to the core's conditions (prelude only, empty
# axiom reports) and sit outside it by direction: no core module but the root `Becoming` imports a
# ring module, and no instance imports an application (`ring_direction`).
INSTANCES = ["Becoming.Hexagrams", "Becoming.HexagramPlaces", "Becoming.HexagramCommuting", "Becoming.HexagramLaws", "Becoming.HexagramSites", "Becoming.HexagramSequences", "Becoming.PlaceTransitionNets", "Becoming.RoomNet", "Becoming.RoomRuns", "Becoming.ReaderRebuilding", "Becoming.RuleRebuilding", "Becoming.SinkTriangleFirings", "Becoming.ConnectivityInstances"]
APPLICATIONS = ["Becoming.Dispatch", "Becoming.GuardHorizon", "Becoming.ResponseLearning", "Becoming.Coverage", "Becoming.SeedReach", "Becoming.ScopedReach", "Becoming.OpenedCorrection"]
RING = INSTANCES + APPLICATIONS
# The bridge: emptied by the F3 sweep (19 October 2026). Every bridge and pure join module is in
# lean/history/becoming/Becoming/ with its bytes, checked by the receipts before the sweep; the core
# states the content of the periphery modules they read (SUPERSEDED).
BRIDGE = []
SPINE = CORE + RING + BRIDGE
# Periphery joins (U2, 17 October 2026): modules stating periphery theorems' laws of the base through
# periphery roots whose own axiom reports are not empty. Emptied by the F3 sweep (19 October 2026)
# with the bridge; each declaration of a join, were one added, may carry only axioms it inherits.
PERIPHERY_JOINS = []
CHECKED = SPINE + PERIPHERY_JOINS
# Superseded periphery modules (F3, 18 October 2026): modules whose every theorem the core states.
# Each keeps its path and bytes, so earlier receipts stay re-checkable and files outside the run that
# import it still compile; it is out of this run: nothing compiled here imports it, which the run
# asserts. Each maps to the core modules that state its content (its records' canonical source).
SUPERSEDED = {
    "AcquiredCorrection": ["Becoming.Dispatch", "Becoming.TreeSearch"],
    "AcquiredSegmentation": ["Becoming.LearnedGrouping"],
    "AlignmentDirection": ["Becoming.Frontier"],
    "AlignmentInquiry": ["Becoming.ContingentPlans"],
    "BecomingCompatibility": ["Becoming.ContextArrivalTraces"],
    "BecomingReversibility": ["Becoming.Irreversibility"],
    "ChanceAdequacy": ["Becoming.ChanceFloors", "Becoming.Weighted"],
    "ClassificationRobustJudgment": ["Becoming.Frontier", "Becoming.Lexical"],
    "CompositionalAcquisition": ["Becoming.CodeAcquisition"],
    "CompositionalFormation": ["Becoming.RouteFormation"],
    "CompositionalTransmission": ["Becoming.ResponseLearning"],
    "ConcernExtension": ["Becoming.Lexical"],
    "ContextualWisdom": ["Becoming.AssurancePlans"],
    "ContinuationConditions": ["Becoming.HistoryLanguages"],
    "ContinuationRenewal": ["Becoming.RenewalBound"],
    "CorePredication": ["Becoming.AssurancePlans"],
    "CorrectionInfrastructure": ["Becoming.Acceptance", "Becoming.Keeping", "Becoming.GuardHorizon"],
    "CorrectionReconfiguration": ["Becoming.Reconfiguration"],
    "CutCoverageAudit": ["Becoming.SeedReach"],
    "DerivedHistoryLaw": ["Becoming.SummaryFutures"],
    "DynamicConsequences": ["Becoming.Carriers", "Becoming.Labelled"],
    "DynamicSymmetry": ["Becoming.Carriers"],
    "DynamicUnderdetermination": ["Becoming.Carriers"],
    "EffectiveCommand": ["Becoming.Actuation"],
    "EvaluatorGrounding": ["Becoming.ProfileReach"],
    "EvidenceQualifiedCorrection": ["Becoming.PooledEnvelopes"],
    "ExplanatoryBranching": ["Becoming.BranchingCorrespondence", "Becoming.Granularity", "Becoming.Labelled", "Becoming.Likeness"],
    "ExplanatoryContextualStructure": ["Becoming.Joining", "Becoming.JoiningCodes", "Becoming.JoiningContexts", "Becoming.Presentations"],
    "ExplanatoryFootprints": ["Becoming.Composition", "Becoming.JointCorrespondence", "Becoming.ListFootprints"],
    "ExplanatoryGranularity": ["Becoming.Granularity"],
    "ExplanatoryGranularityBoundary": ["Becoming.Granularity", "Becoming.Presentations"],
    "ExplanatoryGuardedPrograms": ["Becoming.Granularity"],
    "ExplanatoryJoining": ["Becoming.Fragments"],
    "ExplanatoryJoiningAnchors": ["Becoming.Joining", "Becoming.JoiningRoles", "Becoming.Likeness"],
    "ExplanatoryJoiningBranches": ["Becoming.BranchingCorrespondence", "Becoming.Joining", "Becoming.JoiningCodes", "Becoming.Likeness", "Becoming.Presentations"],
    "ExplanatoryJoiningContexts": ["Becoming.JoiningContexts"],
    "ExplanatoryJoiningIncidence": ["Becoming.Joining", "Becoming.JoiningRoles"],
    "ExplanatoryJoiningRefinement": ["Becoming.Joining", "Becoming.JoiningRoles"],
    "ExplanatoryJoiningRegisters": ["Becoming.Joining", "Becoming.JoiningRoles"],
    "ExplanatoryJointness": ["Becoming.Composition", "Becoming.JointCorrespondence"],
    "ExplanatoryLocalUnits": ["Becoming.LocalUnits"],
    "ExplanatoryNecessity": ["Becoming.Carriers", "Becoming.Histories", "Becoming.HistoryLanguages", "Becoming.Labelled", "GenerativeCore"],
    "ExplanatoryResiduals": ["Becoming.Granularity"],
    "ExplanatoryStructure": ["Becoming.Coverage"],
    "ExplanatoryUniqueness": ["Becoming.Coverage", "Becoming.Presentations"],
    "ExplanatoryUniversality": ["Becoming.Presentations"],
    "FallibleInspection": ["Becoming.WitnessRefinement"],
    "FaultTolerantCorrection": ["Becoming.FaultEnvelopes", "Becoming.Transactions"],
    "GeneratedPaths": ["Becoming.AssurancePlans"],
    "GenerativeClosure": ["Becoming.Derivation"],
    "GenerativeComparison": ["Becoming.Alternatives", "Becoming.Metaethics"],
    "GenerativeLossComparison": ["Becoming.StrictTransport"],
    "HistoryRealization": ["Becoming.HistoryLanguages", "Becoming.Joining"],
    "JointContinuationClassification": ["Becoming.Bundles"],
    "JointInterpretation": ["Becoming.Derivation"],
    "KnowledgeCorrespondence": ["Becoming.PartialReadout"],
    "OpenFutureRevision": ["Becoming.Handoff"],
    "OperativeCoherence": ["Becoming.Dephasing"],
    "OrganizationalRuleInheritance": ["Becoming.RuleHandoff"],
    "PositionedPositiveReason": ["Becoming.SecuredContent"],
    "PositiveGroundUncertainty": ["Becoming.SecuredContent"],
    "PracticalJudgment": ["Becoming.Frontier", "Becoming.Lexical"],
    "PracticalReach": ["Becoming.MoveOutcomeProcesses"],
    "ProtectionPriorityRival": ["Becoming.ScoreRepresentation"],
    "RelationalBecoming": ["Becoming.ActivationCapacity"],
    "RelationalDynamics": ["Becoming.Carriers", "Becoming.Labelled"],
    "RelationalGrounding": ["Becoming.Bundles"],
    "RelationalOrganization": ["Becoming.Frontier"],
    "RelationalReduction": ["Becoming.JointPhase"],
    "RenewalComparison": ["Becoming.ActiveReading"],
    "RenewalRecovery": ["Becoming.RenewalFlow"],
    "StandardsBridge": ["Becoming.Narrowing"],
    "SystemsOrganization": ["Becoming.ProjectedLaws"],
    "WholeGroundCoverage": ["Becoming.ScopedReach", "Becoming.SeedReach"],
    "WisdomResponseStructure": ["Becoming.AssurancePlans"],
}
PURE = FOUNDATION + CORE + RING
RECEIPT = HERE / "becoming-verification.json"
RETAINED = HERE / "becoming-checks"

SCOPE = (
    "GrammarLaws: the five shared laws on the grammar, for every carrier and relation: closure is being the "
    "occurrence itself or reached, and a region of the steps of time every step keeps holds from where it holds "
    "on, a closed region is not gone out of, an occurrence's closure among them, the closure under the "
    "converse is the closure read backward, a closure through borrowed steps lies "
    "within o's or a's closure, and the two lie within o's under a larger relation where a lies within it; "
    "perfect pairings of finite lists under a relation conserve count, are exactly "
    "equal count under the one, compose, join, gather over a family and carry over a stretch under the closure, so "
    "the count law at a step and over a stretch is exactly a pairing of units, near-definitional; counting a "
    "region, a pairing keeps the count on every region not gone out of either way, which is one the relation "
    "does not cross and one closed both ways, and under a class decided by "
    "a test is exactly equal count in every class, and the census of a step pairs the units before with those "
    "arising to the units after with those ceasing; an occurrence is "
    "drawn exactly where it reaches something that does not reach back, with the successor fixed at what it reaches "
    "one reaching itself is not drawn, along a line a list holds merging nothing at its places brings it back to its "
    "start, and within finitely many occurrences with successors merging nothing is every occurrence reaching itself "
    "under a fixed successor; where every course of no rise then a least fall ends, the falls along a line that does "
    "not rise do not recur, rest being no case of being drawn either way; within m steps and then within n is "
    "within m + n, and a course of regions each of whose rounds holds what every condition held holds at round n "
    "exactly where everything reaching in n steps held at the start, with memory within n steps; steps split as "
    "they compose, steps read backward are steps of the converse, and an unending line has steps of every length; "
    "passing through a word's relations in turn composes along joined words, reads its last letter last and the "
    "reversed word by the converse relations backward, merges nothing where no letter merges and keeps alike where "
    "each goes alike, n steps being its case for one relation and six laws of n steps its cases; "
    "going alike is "
    "constancy where the "
    "successor is fixed and a successor available, and a map's image has a fixed successor exactly where sameness "
    "under the map goes alike, and a map preserves a relation exactly where its image lies within the other; "
    "with a fixed successor a class's core goes alike, and with a successor everywhere too it is the coarsest "
    "class inside the class that goes alike, which off a fixed successor the core need not; "
    "widening of relations is a strict order excluding keeping and being mixed, and a "
    "transitive relation joined to the strict part of a transitive relation containing it is transitive, and "
    "irreflexive where the first is. Frame's "
    "closure is the grammar's, and the models' laws of closure, finite runs, lumping and order are proved from these; "
    "balance is represented both ways in Flow and not derived. "
    "CommonResponse: the occurrences at which a region holds throughout their closure under a relation form "
    "the largest region closed under the relation inside it, the invariance kernel at a process's steps, whose two laws in Viability are proved from "
    "it; a response common over a reading within a requirement exists exactly where the acts' kernels cover the "
    "situations, and for a reflexive and transitive reading along the reading itself; finer readings keep it, "
    "under staying the same it is the requirement covering, under the reading that tells nothing apart, on an "
    "inhabited carrier, one act everywhere; a rule from what a map reads gives one with no choice; where the requirement gives exactly one act "
    "at each situation, one common over a map's sameness exists exactly where the image of the response relation along the map has a fixed "
    "successor, on a carrier keeping situations and acts apart; witnesses that reflexivity, transitivity, "
    "covering, one act and the sum carrier each do work, and that an act at every situation, or one shared by "
    "every two, need not give one. "
    "GrammarTransport: the grammar's listed terms are kept by a one-to-one correspondence of models carrying the "
    "relations they read, carrying being read through the grammar's image and kept by its operations, a predicate "
    "carried as its partial identity; ending on every branch reflects along any map carrying continuation from a "
    "closed region, and going on along some branch along any map lifting continuation; steps, "
    "passing through a word, within n steps, closed regions, a "
    "fixed successor and predecessor, going alike and going on along some branch are kept, and correspondences "
    "compose side by side. "
    "ShownOrder: every transitive relation in which what is chosen stands above every other open alternative "
    "contains the reach of the relation the choices show; some strict order does exactly where nothing shown returns; "
    "then the positive comparisons every such order shares are exactly the shown reach, and beyond that reach no "
    "comparison is forced; reach with one pair added is reach without it or a path through the pair, and adding a "
    "pair leaves no cycle exactly where there was none and the pair's second member neither is nor reaches its first; "
    "choices required only to be maximal force no positive comparison; one search run with either of two orders "
    "according with one choice chooses alike on the menu met and apart on a menu met after. "
    "GrammarCrossing: for every carrier, relation and region, nothing in a region goes out of it along the "
    "relation exactly where what is not outside it is closed under the relation; not going out and being closed "
    "coincide where membership is stable, and that they coincide "
    "for every relation and region is exactly excluded middle, a lemma of that law; nothing comes into a region "
    "along a relation exactly where nothing goes out of what lies outside it, along a symmetric relation nothing "
    "goes out exactly where nothing comes in, and some relation that is not symmetric has a closed region come "
    "into; a line under any class from a member of a region to something outside it means the region is not one "
    "nothing goes out of, and where every step of continuation keeps to the region or goes from a member to "
    "something outside, the line has a step from a member to something outside, reached from the start and "
    "reaching the end, and every step is of one kind or the other where membership is decided. "
    "GrammarPath: a line under a class that must pass through a set holds a member of it alike to its start; "
    "under a constant class, and up to the net's end, everything downstream of anything alike to a member whose "
    "effects the class holds is alike to it and on its line, and given the regularity that is equivalent to holding "
    "the effects; a relation under which a line ends at an occurrence that still conditions something is not constant up to the net's end; "
    "witnesses that neither premise can be dropped from these laws, a finite net with two families, and one with a "
    "shared condition "
    "where every premise holds at once; under constancy up to the net's end what leaves the class at a member "
    "follows every alike occurrence that conditions anything, and a class can leave a member's effects out; read at a member's class, "
    "constancy up to the net's end carries these laws and asks more than that a line end only where the net does; how "
    "what lies outside is divided enters only through effects that leave the class and is idle where the class holds "
    "the effects of a member that conditions something, and where a predicate decides the member's class the split of "
    "it from the rest asks least; with no regularity assumed, everything downstream of a member is on its line "
    "exactly where the class holds the effects of the member and of each stage of its line, which needs the member's "
    "effects held, excludes a line that ends while its last stage still conditions something, and does not need the "
    "condition at the member's class; where the member conditions something, that condition is that it and each "
    "alike occurrence follow each other, so how what lies outside is divided bears on it only through what is alike "
    "to the member's own effects that leave the class. "
    "With the successor fixed where the class leads, constancy up to the net's end is going alike with it decided, "
    "of whatever the class leads to from an occurrence that conditions something, whether that one conditions "
    "anything; with no premise, constancy is constancy up to the net's end with a next where the class leads from "
    "one that has one; and a witness shows the fixed successor cannot be dropped. "
    "GuardedStep: a determined law's step while it can go on relates a configuration to the one after it where it "
    "can go on and to nothing where it cannot, so a line on it can end where the net ends, which on the whole step "
    "it never does. The cut step lies within the whole step, is the whole step where it can always go on, has a "
    "fixed successor, and continues under a class exactly where the whole step continues under it and it can go "
    "on. A configuration conditions nothing exactly where it cannot go on and has a successor in a line under a "
    "class exactly where it can go on and is alike to the configuration after it; n steps lead to the orbit's "
    "configuration n steps on exactly where it can go on at each of the first n configurations of the orbit, and "
    "under the one the line never ends exactly where it can go on at every configuration of the orbit. A value "
    "class goes alike exactly where two configurations of one value that can both go on go to configurations of "
    "one value, and is constant exactly where of two configurations of one value, where the first can go on, the "
    "second can too and their next configurations are of one value. For any relation, where whether it can go on "
    "is decided at every configuration, constancy up to the net's end is going alike; the decision cannot be "
    "dropped: on two configurations left where they are, one always able to go on and one able exactly where a "
    "proposition holds, the cut step goes alike under the one and its constancy up to the net's end decides the "
    "proposition. From a configuration that can go on, the guarded history of the law under one disturbance is at "
    "n the orbit's configuration exactly where n steps of the cut step lead there and it can go on there. "
    "GrammarCases: small witnesses of two of the source texts' test systems and two narrower stand-ins: decay "
    "an alteration in a net with no cycle, the step not in the regularity of intact or not in the net of "
    "possibilities and the time left in it in a history within that net; two overlapping identities, positions "
    "differing by class, their union not a class; a line of descent generating at two grains; two family lines, "
    "a class between a member's and the one whose core goes on through births; two lines sharing a "
    "condition, one reaching the other through it under the one where the members affect it and under no relation "
    "where they only feed from it; a third thing joined three ways to two families and their condition; a belief whose "
    "rate grows with its number, the rate read in its regularity. "
    "GrammarScope: the condition that every occurrence lies on every center's line under a class, or in its "
    "family, either at a class giving it at every coarser class; lying within a closure along a relation is "
    "being reached on a line under the one of it, so the condition held de se along a relation is the root's "
    "at the one of that relation taken as the net, and living significance follows on the own-closure reading "
    "of claims; along a net with no cycle, where the condition holds, every standpoint has the same center; what continues under a "
    "class past the end of a line under another relation lies on the line; a class's core continues something "
    "exactly where some line under it goes on without end; two lines of descent, endless and ending; the class "
    "of being joined has 缘 as its continuation, is the finest such class and is constant where every occurrence "
    "conditions something. "
    "RoutesToC: what would give an order meeting C on a listing, not deriving C from anything. Where help reads no order and holds at a datum, "
    "a premise giving C there with it implies C there, and such a premise that C also implies is C there; on a "
    "frame reading a course by what it admits on a listing, every claim counted, an order meets C exactly when it is increasing in "
    "admission, and with every item marked an order is self-concerned exactly when it meets C there; one course widens another exactly when no chooser, under any "
    "valuation and any value of refusing, does worse and some does better, and an order is increasing in "
    "admission exactly when it ranks above whatever that holds of; for every widening some chooser in a range "
    "does better exactly when for each listed item some chooser in it puts that item above every other and "
    "above refusal; witnesses stop the route at imposed admission, an order not the chooser's, and several "
    "choosers on one menu, where every order meeting C on that frame ranks the wider above while the net weighting falls, what the chooser takes stands lower in the "
    "reading order, or what each gets falls at the only mutual best response; over every profile of self-concerned orders ranking no widening "
    "below, the Pareto relation is increasing in admission exactly where every listed item is some standpoint's own, "
    "and an order ranking below what adds nothing to its own stops it; on three items no positive weighting's order is exactly "
    "widening; given a widening by one item, a transitive order is increasing in admission exactly when every such "
    "widening gets one verdict and the given one is ranked; on a listing of what lies downstream, with the class of one's "
    "line holding it, self-concern gives increasing in admission. "
    "FlowCenters: the standpoints and the relation of the own-closure reading read off a flow. An element returns along a relation where "
    "whatever lies within its closure has it within its own; held de se at the returning elements, given one, the presupposition is the "
    "condition exactly where every closure is the whole. On a flow, held de se along affecting at the formations whose acts return, the "
    "condition gives mutual dependence; with every formation a center, along feeding it is mutual feeding. On finitely many formations with "
    "reach decided every formation lies within the influence closure of a returning one, so the step along being affected at them gives the "
    "condition, and held de se along being affected the condition is their lying in one loop. Witnesses part the returning formations from a "
    "supplied center, the relations from one another, and self-bearing standpoints from returning ones. "
    "PersistingChoices: what persisting shows of an order. Mutual dependence gives "
    "the continuation condition held de se along being affected and along affecting, each exactly mutual dependence where "
    "every formation is a center; some strict order accords with choices and makes required comparisons exactly where "
    "the shown relation with them added has no cycle, and where the choices come from a strict order and no choice ends, some puts "
    "keeping above ending; a line persisting through arbitrarily late cohorts never overdrew the gated family it depends "
    "on from a short stock, so where an ending choice is realized as such an overdraw, the choices come from a strict "
    "order and only ending is at stake on the occasions met, its choices are consistent with an order increasing in "
    "its own continuation there; a course never met that widens another and adds to the own continuation is ranked "
    "below it by some such order; and in one "
    "witness a persisting line whose choice accords with a strict order is consistent with no such order; in another, "
    "with every course met, two crossed choices are consistent with none increasing in its own continuation; and "
    "where a line persists, the web's actual levels are never a listed level path. "
    "BeyondCoupling: what selection read off continuation cannot reach. A selection read off a group's continuations "
    "decides a level history by each member's admission at every step, or by what couples into the members at every "
    "step, over the whole run; two acts of a part, laws of what has stood, the first reading through its members' "
    "coupling, agreeing on what couples into a group's coupling closure, the rest following a law reading through "
    "coupling and both courses feasible, are selected alike by every such selection of a pool within the closure, and where the act reads significance only within it so are two "
    "significances agreeing there; a significance read as each center's closure under a relation is the condition "
    "exactly where every closure is the whole, is not on a relation with no cycle and two distinct centers, and is not "
    "wherever a center\'s own closure lies within its coupling closure and something lies beyond that; two histories are "
    "selected alike by every selection read off a group's couplings exactly when they are alike through every "
    "member's couplings at every step; witnesses in the clearing and the diversion, one a failed candidate. "
    "OwnClass: a center's own class. At an occurrence that conditions something, a class meeting constancy up to the net's end "
    "at the occurrence's class and holding its effects has its block closed under the net, and the converse holds where it is "
    "decided of each alike occurrence whether it conditions something; the classes meeting both are closed under meets of two and "
    "of any family with a member, and not under joins; the least is the occurrence with everything downstream of it, wherever "
    "some class meets both, and with no decision at an element returning along the net; under every such class the line reaches what the one's reaches, so with each center under such a "
    "class the per-center condition along the net is that at the one; the identity meets the first everywhere and the second nowhere an "
    "effect differs from the occurrence, and the first alone is not closed under meets; read on a flow with the class of a "
    "formation's coupling closure, everything downstream lies on the line exactly where everything within reach lies within that "
    "closure, with coupling by threshold only exactly where acts return, and the line is the formation's loop. "
    "ConditionInTime: the continuation condition in time. On a relation with no cycle the returning elements are the "
    "elements related to nothing; where every condition comes at an earlier step than what it conditions, the condition "
    "on the root holds exactly where from each center everything at a later step is reached and nothing else lies at or "
    "before the center's step, the second part alone admitting one center, and over what comes after two centers can "
    "meet it. On occurrences read off a flow, an exchange before a need and a formation going on, no occurrence returns; held "
    "de se at every occurrence the condition over every step fails wherever there is a formation, from some step on it "
    "is exactly mutual dependence in time from every step, "
    "and over every later step exactly each formation affecting every other at the next; mutual dependence in time "
    "gives mutual dependence, not conversely; witnesses where it holds with two formations, where the two forms part, "
    "where it lapses and where the condition read across all steps holds and it fails; a line with a member after a "
    "window of joint excess never had that window. "
    "ReadingsPersist: which readings persist. A world whose relata act by the readings they carry is, where a part "
    "carries one reading, the part acting by that reading's act; a balanced flow following a law of what has stood has the "
    "levels it generates, and the course is feasible; the line read off a flow is descended in it and carries its "
    "founders' inherited reading, and with ending read as an overdraw of the course, where every occasion picks that "
    "reading, the realization premise is the identity; a line reaches a relatum before a step where a member then "
    "exchanged with what the relatum requires. Standing late selects no reading beyond the line's coupling closure: two "
    "readings whose acts agree on what couples into it leave the line's standing late alike, and persistence implies "
    "standing late. With the pool read off the course, selection by persistence registers no removal where the lines "
    "settle, and read off a fixed pool it is turned by every removal; a reader whose closure the alternatives agree on "
    "is kept or removed alike. Witnesses: a line, its source, a habitat and a dweller, every course generated; where "
    "nothing comes back the line clearing the habitat persists as the line sparing it does, and its course removes the "
    "dweller's line; where the dweller renews the source the clearing line ends, while selection read off the course's "
    "pool still passes. "
    "ReadOffInTime: when a selection read off continuation reads a loss. The relation in time read through either of "
    "two courses, with coupling by level, is the potential route of a difference, where the source goes on; the first "
    "step at which some member is admitted under one course and not the other is the earliest a selection read off "
    "the members' continuations can tell them apart, and under the deadline premises it comes no earlier than the "
    "relation in time meets a member, while a gap within a member's margin leaves its admission as it is. A course is "
    "recoverable at a step where a feasible course agreeing with it so far keeps what is asked, its point of no return "
    "the first step it is not; a loss is readable in time exactly where the first step apart comes before that point, "
    "and too late where nothing differs until then, the route has not arrived, the gaps stay within the margins, or "
    "the members read only what is lost. Witness: a regime whose exact point is the point of no return, a step before "
    "the visible loss, read in time by a near gauge, at the point by a mid gauge, past it by the dweller's own "
    "continuation, and late by the route alone along two relays with no margin. "
    "TurningInTime: a line that ends where the net ends, or ends while the net goes on, on a pair of a way and a "
    "level whose step gives the way after a step and the level after it, with a next only where the level meets a "
    "need (at a need of nothing the whole step). The class of ways is constant up to the net's end exactly where "
    "no two levels that meet the need give one way two different ways after a step; it is constant exactly where, "
    "from a level that meets the need, every level meets it and gives one way the same way after a step, so, given "
    "some way, exactly where nothing is needed and no level makes a difference; its core does not relate a "
    "configuration whose level meets the need to one of the same way whose level is below it. Where outside a set "
    "of marked levels the way after a step is a given function of the way alone and no marked level meets the "
    "need, the class of a kind that function takes alike to alike is constant up to the net's end and lines of n "
    "steps from one way at two levels reach one way; up to the first marked level of the course as it was, the "
    "course is that course. With a positive need, no marked level meeting it, and the level of the course as it "
    "was given at most r and taken more than r at every step, the line reaches within as many steps as its "
    "starting level a configuration that conditions nothing; the regime of RegimeMargin, nothing given from "
    "nothing, giving short of H below y, uses of at least H along the orbit and a start below H + y, meets these "
    "premises. "
    "Where the step under no use keeps every level up to hi within hi, so does the step under any use; with "
    "nothing given from nothing, that cap, a start at most hi and the use rising strictly at each of the first hi"
    " steps of the orbit, the level of the course as it was is nothing at step hi + 1, and the first step at "
    "which the use is at least the level comes within hi steps; with the function outside the marks and a "
    "positive need that no marked level meets as well, the line reaches within hi + 1 steps a configuration that "
    "conditions nothing: an ending, the rise of the use given. "
    "With decided marks and the course as it was coming below the need, the line never ends exactly "
    "where at the first marked step of the course as it was, the need met there and before, the line from the "
    "next configuration never ends; this split is a case of the same split under the weaker premise that at some step of the "
    "course as it was the need is unmet or the level is marked; from a way of a kind every step keeps that uses H2, under RegimeMargin's "
    "premises for H2 up to hi, a positive need at most H2 + y2 and the level at most hi, the line never ends "
    "exactly where the level is at or above H2 + y2; composed, with the way after a marked step of that kind, uses "
    "of at least H1 along the orbit, giving short of H1 below y1 and a start below H1 + y1 and at most hi, the line "
    "never ends exactly where at that step the level of the course as it was one step later is at or above "
    "H2 + y2. The last two are each the case c = hi + 1 of a law in which the kind need be kept by every step only at a level from "
    "H2 + y2 up to below a positive level c, every way's step takes every level from c up to hi to a level from c "
    "up to hi, every way the course reaches uses at least H2 (in the composed law, every way the pair's course reaches from "
    "every way of the kept kind at every level), and, in the composed law, the level after every marked step "
    "of the course as it was is at most hi in place of the start at most hi; with nothing given from nothing and "
    "giving short of H below y, a positive level that a step under a use of at least H does not lower is at or "
    "above H + y; with the function outside the marks, decided marks and a way after a marked step of the kept kind, "
    "a kind kept by every step at "
    "the levels of a band is kept at every level, or every level of the band is marked. "
    "Where at a level that meets the need the way after the step is of another kind, the line under the "
    "kind's class ends there while the net goes on, and with a kind the function keeps and some unmarked level "
    "that meets the need the kind's class is not constant up to the net's end at that member's class. At a need of "
    "nothing ClosedCapture's joined two-level step, regrouped, is the pair's step: the course under "
    "PoolFromCourse's windowRead is a course of the pair, the course under ClosedCapture's joinRead is it as it was, "
    "and the two agree up to the first step at which the level of the second lies in the marked interval; under "
    "the premises of RuleCapture's turn_locked the configurations that are Locked form a region closed under the "
    "step, so at a Locked member the class lockedAlike is constant up to the net's end at its class; along the step as it was a Locked way stays Locked, and with a positive need, no marked level meeting it and the level of the course as it was given at most r and losing more than r at every step, a Locked start reaches a configuration that conditions nothing, still Locked; along that step from a Locked way the share and the rule are never below the start's, so with the level stepping by the regime, a positive need and no marked level meeting it, nothing given from nothing and giving short of H below y, a Locked way that uses at least H wherever its share and rule are not below the start's, from a level below H + y, ends Locked where the net ends, on the window too, with the start below H + y, the floor on the use and that no marked level meets the need given; with a cap on the level and a use that rises under each step of the lock wherever the share and rule are not below the start's in place of giving short of H below y, the floor on the use and the start below H + y, a Locked start ends Locked within hi + 1 steps: an ending, the rise of the use given; that rise holds where the share is a natural number every favouring rule raises strictly, the use is that number times a positive amount, favouring is kept by a rule not lower and the start's rule favours; no law concludes that the use depends on the share or the rule; where every step reads and the window's reading gives, at every level of the window, a rule of which a given predicate holds, the rule after a step at such a level is one too, so on a window starting at or below H2 + y2 and ending at or above a positive level c, with ways whose rule meets the predicate using H2, every way using at least H2, under turn_locked's premises from a Locked start whose ways with share and rule not below the start's use at least H1, from a level below H1 + y1, with nothing given from nothing, giving short of H1 below y1, RegimeMargin's premises for H2 up to hi, a positive need at most H2 + y2, every way's step taking every level from c up to hi to a level from c up to hi and the level after every step of the lock's own course that the window reads at most hi, the line never ends exactly where, at the first step of the lock's own course that the window reads, the need met there and at every step before, the level one step later is at or above H2 + y2; nothing is concluded about whether the way that goes on is Locked, and from one start that is not Locked the two sides differ, the other premises met there by an argument, not a Lean statement. A window that reads at every step and sets the share as well as the rule is the lock's step as it was outside the window, and the window that sets only the rule, reading at every step, is pointwise its case; given that it sets a Low share and a kept rule, that the rule read off a Low share is kept and that a Low share stays Low under a kept rule, under turn_locked's premises from a Locked start, with the floor H1 on the use wherever the share and rule are not below the start's, the start below H1 + y1 and at most hi, a way with a Low share and a kept rule using H2, nothing given from nothing, giving short of H1 below y1, RegimeMargin's premises for H2 up to hi, a positive need at most H2 + y2 and no premise on where the window lies, the line never ends exactly where, at the first step of the lock's own course that the window reads, the need met there and at every step before, the level one step later is at or above H2 + y2; these three, and the overdraw of the course as it was, are given; under those three, after a step of the pair's course at a level the window reads, and so from the step after the first such step of the course as it was, the share is Low and the rule kept at every later step, nothing said of the level. The marks, the function outside them, the kept kind and its one use are "
    "premises. For a level course that never rises, with its turns to one standing use as the feasible courses and "
    "the need met at every step as what is asked, under RegimeMargin's premises it is recoverable at a step exactly "
    "where its level there is at or above H + y, so its point of no return, a step, is the first step below "
    "RegimeMargin's point of no return, a level; on the pair its level course is the course as it was turned one "
    "step after the first marked step, and the line never ends exactly where that step comes before the point of "
    "no return of the course as it was. Witness: three courses from one start under one giving and two uses, the line going on where first "
    "marked at step 0 or 1, turning and ending at step 2, its line under the class of ways ending while the net "
    "goes on, and ending as it was with no mark; on the lock's own types a Locked start meeting every premise of the regime's lock law and ending Locked, its share left as it is or rising; with a window that gives the rule false, read at eight only the right side of the composed law holds while the line ends, read from six to below ten the line goes on from nine and ends from seven, read from six to below nine the level is first read at step 1, then holds at six and the line goes on, and from one start that is not Locked the line goes on with no step of the lock's own course at a level the window reads. "
    "With the use the share, raised by one at each step, from twelve, the rising lock law applies and the line "
    "ends Locked within 13 steps, computed in seven, while at the start no H at most the start's use and y with "
    "giving short of H below y put twelve below H + y; with a window at eight that sets the share to nothing as "
    "well as the rule to false, from nine the line goes on, through the share law at T = 1. "
    "LevelAlone: a reading of the level alone, over every marking that does not mark the start's level. A "
    "marking is a decided set of levels, with one fixed correction as the way after a step at a marked "
    "level. With the regime at the corrected use, a use that rises strictly for hi steps and the first "
    "step D at which the level of the course as it was differs from the start's: given that the course as "
    "it was stays below H2 + y2 once below it, some marking silent at the start's level gives a line that never ends exactly "
    "where the level at step D + 1 is at or above H2 + y2 (the + 1 is the lag: the step from the first marked level is still taken under the use as it was), and exactly where the marking of every level "
    "but the start's does; that premise holds where the corrected use is no more than the course's first "
    "use, and, for any corrected use, where the step under no use does not fall as the level rises and "
    "the start's own step does not raise the level. Given that premise the same is said as recoverable at step D + 1 and as no such marking succeeding "
    "exactly where there is a point of no return at or before it; under the last two premises, with H2 + y2 <= hi besides, in the use at step D. Five worked courses; two "
    "meet every premise of the latter law but one and have its two sides apart. The correction is handed "
    "in and no law of TurningInTime becomes a case. "
    "LineOnAStock: a line on a stock, units that leave offspring on a renewed level. A unit has a need, a use and"
    " the units it leaves; after a step each unit of the way whose need the level meets leaves its kids and the "
    "others leave nothing, and the level is the regime's step under what the units present take together; the net"
    " has a next while some need is met, and the course is read as generations of descent in SelectionTerm's "
    "sense. With no premise on the stock, two levels that meet the same needs among a way's units leave the same "
    "next way, exactly so where every unit of the way has a kid, and two courses from one way, under two givings,"
    " two uses and two start levels, whose levels meet the same needs step by step have the same ways and the "
    "same number born. With nothing given from nothing, the step under no use keeping every level up to hi within"
    " hi, each unit's kids together taking more than it, every descendant needing something and a start that is not empty,"
    " at most hi, with every need met, a first unmet need comes at a step from 1 to hi + 1, the way until then "
    "the generation of descent with no giving, use or level in it; that the level fell or that the net ends is "
    "not concluded. With kids needing no more than their parent as well, the level there is below a need the "
    "start met and below the start level; without that it need not be (a countermodel). With each unit's kids together taking more than it, "
    "positive needs, kids needing no more than their parent, nothing given from nothing, the cap and a start at "
    "most hi, the net ends, with no bound on the step; without kids "
    "needing no more than their parent, or with a unit's kids together taking the same in place of more, it can go on "
    "(countermodels); with each unit's kids together taking more than it, nothing given from nothing, the cap "
    "and a start at most hi, where every unit needs the same positive amount the net ends within hi + 1 steps. With nothing "
    "given from nothing, the cap and a start at most hi, a closed line among other units, each of whose units "
    "needs something, has kids of the line that together take more than it, and has no kid that needs "
    "more than it, is gone from some step on. A closed line "
    "of one need m, each of whose units has kids of the line that together take no less than it, with giving at "
    "nothing below m and, given, the line taking at the start more than every giving, is gone from some step "
    "on. With each unit's kids together taking exactly what it takes, every unit "
    "having kids, kids needing no more than their parent, every descendant needing something, nothing given from "
    "nothing, the start at most hi and the regime along the course, the net never ends exactly where the course "
    "comes, some need met at every step before, to a configuration that holds; WayOfUnits' condition for any "
    "number of units is its case of units leaving themselves. With no unit outside a line leaving a unit of it, "
    "what is gone of the line does not come back; units that take nothing and leave only units like them leave "
    "the levels, and the way once they are taken out, as they are, and can change whether the net ends; while "
    "what the way takes is within the level, the level and everything taken balance the start and everything "
    "given over any stretch. Whether the net ends is not monotone in the start level (a witness). The needs, uses"
    " and offspring, the premises on them, the cap and the regime are given; nothing makes a new kind; nothing is"
    " about a trained system. "
    "WayOfUnits: a way of units, a turn with no mark given. A unit is a level it needs to go on and "
    "what it takes from the level at each step; a way is the list of units present. After a step the way is the "
    "units whose need the level meets, and the level is the regime's step under what the units present take "
    "together; the net has a next while some unit goes on. Where the level is below the need of one unit of the way "
    "and meets the need of another, the line under the way's class ends there while the net goes on. With every "
    "unit of the start needing something, nothing given from nothing, the start at most hi, and, at every way the "
    "course reaches with some unit going on there and at every step before it, giving short of what the way takes "
    "below y of it, meeting it from there up to hi and the step keeping the level within hi, the line never ends "
    "exactly where, the net going on until then, the course comes to a way that is not empty, every unit's need met "
    "at the level and the level at or above what the way takes and y of it. For a first unit needing m and taking h "
    "and a second needing n at most m and taking H2, under TurningInTime's regime premises with H1 the sum of the two "
    "uses and a start below h + H2 + y1 and at most hi, the line never ends exactly where, at the first level below m "
    "of the course as it was, n is met and the level one step later is at or above H2 + y2: TurningInTime's exact "
    "condition on a carrier of two values, the first unit there or ended, whose marks, kept kind and uses are "
    "proved there, with a transfer from the units' line to the carrier's. A line of two units that never ends, the second needing "
    "something, stays at or above H2 + y2 where nothing is given from nothing and giving is short of H2 below y2. So, "
    "with n at most m, nothing given from nothing, Short, Meets and Keeps at the second unit's use and a start at most "
    "hi, a greater need of the first unit, or with the same needs and the same sum taken more of the use on it, never "
    "ends a line that did not end; where something is given from nothing both fail (a witness). With n at most m and a first unit that takes nothing, under any giving and from any start, the line never "
    "ends exactly where the line of the second unit alone never ends; with giving short of H2 below y1, the start "
    "below H2 + y1, nothing given from nothing and n positive, it ends. The needs, the uses, y and the regime's premises are given; "
    "units only end; the marks of a way that conditions on a reading are not derived. "
    "With each unit leaving itself, LineOnAStock's way after a step, what a way takes, step, course, net, Holds "
    "and Regime are this module's; six declarations are derived from LineOnAStock's laws at that case "
    "(unending_iff_holds, its statement unchanged, fixed_while, unending_taken_below, course_fixed, step_falls "
    "and the decision of Goes); the comparisons of two units rest on it through step_falls and the unit that "
    "takes nothing through fixed_while, while ends_while_net_goes and two_units_iff use no law of it; thirteen "
    "helpers that no proof uses any longer were removed, general forms of most of them in LineOnAStock. "
    "Witness: two ways from one "
    "start under one giving, the same needs and the same sum taken, the line going on where the first unit takes "
    "four and ending where it takes one. "
    "LineOnAStockCases: two built examples with the sizes and levels of courses of a line on a stock. "
    "LineageRegimes' multiplying takers have at every step the family size, pool and activity of the course of a "
    "doubling unit with nothing given, on which way_ends' premises hold (checked where the law is applied, not a "
    "conjunct); LineageDrawdown's gated drain has the family size, the pool with the renewer's gift on it and "
    "the total of the draws of a course of this model, the renewer's giving being this model's gift of the "
    "example's pool, and on that course fall's premises hold at the line of the drawers from step 1 (checked "
    "where the law is applied, not conjuncts). Each example's ending already follows from "
    "its own Lean, which the equalities take as input, and the laws add nothing about the examples; the "
    "organisms' identities, and the need, are not equated. "
    "WayUnderARule: a way of units on a stock under a rule set again at every step from the way present and the "
    "rule in force. Under a rule a unit leaves its kids; the test at a configuration is that it holds and neither "
    "the rule in force nor the rule set next favours. Given that which rules favour is decided, that under a "
    "favouring rule each unit's kids together take more than it and under any other they together take what it "
    "takes, that kids need no more than their parent, that every unit the course reaches needs something, that "
    "nothing is given from nothing, the start at most the cap, and the cap and the regime's premises along the "
    "course: the course comes to a step with the test, some need met at every step before it, or to a first step "
    "with no need met, whatever sets the next rule; a built course has both. Where also every unit has kids under "
    "a rule that does not favour, the next rule is a monotone reading of a share not raised under a rule that does "
    "not favour, and a rule above a favouring rule favours, the first outcome lasts, so the net never ends exactly "
    "where the course comes to a step with the test, some need met at every step before it. Where the next rule is "
    "a monotone reading of a share, a rule above a favouring rule favours, the share is not lowered under a "
    "favouring rule and the start is locked, the rule favours at every step up to and including the one after the "
    "first step with a need unmet. Both carryings of the rule are calls of RuleCapture.turn_locked. Two built "
    "courses differ in one unit of one need, one never ending and one ending. At one rule the course is "
    "LineOnAStock's, whose unending_iff_holds and way_ends are calls of these laws. No response "
    "is derived beyond a unit whose need is unmet leaving nothing. "
    "ReadingsSpread: how readings form, spread and lock. Revision at descent is the reading loop's update read "
    "across a step; a region of readings counted at its carriers moves by Price's equation, the revisions into and "
    "out of it being its transmission terms, so with inheritance it moves by selection proper alone and at fixation "
    "by revision alone. A region every supported member carries is not selected against, and where no carrier is "
    "active, or every carrier requires a stock drawn below its need, the next carriers are the revisions into it. "
    "Read off the slots standing, the share selects no reading beyond the lines' coupling closure. A region fixed at "
    "a step and closed under revision on the course stays fixed; with variation drawn from what is present, "
    "fixation is a lock, and removing the other readings' carriers closes the region under copying. Witnesses: a "
    "share rising by selection then falling by revision; the lock both ways; and a commons, every course generated, "
    "where a reading drawing on a dweller's habitat spreads and keeps its share where nothing comes back, spreads "
    "then ends with every line where the dweller renews the source, and spreads then ends where it overdraws its "
    "own source. "
    "PremiseWitnesses: premises met and failed. The condition on the root varies with the net: at the one the "
    "endless line of descent meets it at its first birth and two family lines with nothing between them fail it, "
    "in families likewise with a third thing apart, and along the converse of the net the descent that ends meets "
    "it while the endless line fails it from every center; a statement reading no order fails, for every order, at "
    "a datum where it entails C on a frame with an extension; lifting is met and failed on one frame; with "
    "equality decided, widening on a listing is a chain of widenings by one item, so an order transitive on "
    "courses is increasing in admission exactly when it ranks every widening by one item above what it widens; "
    "self-concern and being increasing in admission coincide for every order and listing exactly where the "
    "marking reads everything, which at reach from a center is the condition on the root and along a relation "
    "the continuation condition held de se; where that holds and admission is decided, self-concern ranks every "
    "extension between two level paths whose admissions are listed, such paths admitting nothing from some step "
    "on, and once there is a formation no list holds what every level path admits. "
    "PremisesTogether: premises no proof had established, met together with their laws' other premises in small "
    "models: the link to C between listed level paths, also with self-concern and the condition held de se; "
    "removing idle steps; mutual feeding; joining with listed outcomes, listed roles and a connected root; a "
    "reconfiguration's bound; one relation for both readings of matched courses; portions returning less than "
    "one for one, in whole amounts the case of a portion that never rises. "
    "GrammarRegularity: from a step continuing under the core every occurrence its line under the core "
    "reaches has a successor under the core; a step into an end leaves the core, and so does the last step of "
    "every line that ends; a move of a process read as a relation, a process with every move possible and "
    "going alike by a map having the map's class constant under every move, and a determined one the "
    "converse; the state of a process changing its own rule has a class constant under every move exactly "
    "where the rule makes no difference to it; in closed capture the class of share, rule and step count is "
    "constant along every schedule exactly where nothing beyond the share is read, from a locked start the "
    "line under being locked never ends while every step alters the loss, and a reading turning against "
    "favouring past a loss bound leaves the line under favouring not unending. "
    "GrammarCourse: a determined law's step read as 缘 and a map's values as a class; a relation is constant "
    "under the step exactly where the law keeps it; the same course through the map is the core of the value "
    "class and likeness by bisimulation in the frame by the map is that core; the coarsest class keeping the "
    "values and carrying the law is the core; two moments of a course are one state exactly where they lie in "
    "one class of its core along the steps; a step continues under the core exactly where the line under the "
    "value class never ends; the bounded laws, two courses as one net and learnability restated through the "
    "core. "
    "GrammarCandidates: correlatives as the two ends of one relation are had together; the way back "
    "from a complement to a mark is exactly double-negation stability; position depends on the class "
    "exactly where an occurrence is not its own condition; everything ends under identity exactly "
    "where nothing is its own condition; conditions precede results exactly where the net has no cycle; "
    "the core is never separated at a finite stage and the converse fails in an infinitely branching "
    "net. "
    "GrammarConditionals: the corpus's conditional laws in the grammar, each family with a net where its "
    "condition fails and its conclusion with it; where everything goes on under a coarse class and every "
    "step is parted by a fine one, every occurrence is generating; a line none of whose places comes back "
    "to itself is shorter than any list holding them, so in bounded room it is not endless; what a class's "
    "core puts with an occurrence whose line never ends has a line that never ends; where nothing is "
    "depended on nothing depends, and dependences compose. "
    "GrammarTesting: the core of a class lies in every stage of its approximation, so what a finite "
    "stage tells apart is not in the core; a room in balance and a room held by a thermostat share a "
    "core class under the closed net and are told apart under the net with the window's opening. "
    "GrammarMap: at a fine and a coarse class, a carrying renewal is an alteration; going on along "
    "some branch and ending on every branch exclude each other; generation, keeping and degeneration "
    "on branches, generation and keeping both holding at a mixed point and excluding each other on a "
    "single line; the strong forms (全生成, 全守, and 有终, an end, not degeneration) exclusive and, with "
    "excluded middle, covering, which in every model is exactly excluded middle; renewal does not decide "
    "the region; telling going on from ending at every point is exactly excluded middle; ending on every "
    "branch reaches an end up to double negation and where going on is decided, and that it always does is "
    "exactly excluded middle; renewal without "
    "end and ceasing are going on along some branch and ending on every branch of renewing into; along the "
    "successor a line reaches exactly the later numbers. "
    "MapInstances: on the old base's continuation relations, carrying renewal is a step into a "
    "formation that did not carry on as itself; under passing, generation makes carriers arise late; "
    "read by names nothing generates; along any class, where everything the line from an occurrence "
    "reaches at a step not before it ends on every branch, the line ends on every branch, with no "
    "excluded middle; so at every class within activity, from an active occurrence where nothing the line "
    "reaches at that step is active, the pattern degenerates, and read coarser it does not go on and, "
    "where going on is decided, reaches an end, while that every line meeting the law's premise reaches "
    "an end is exactly excluded middle; consumption held, a family drawn beyond renewal and stopped "
    "passing degenerate the line through one step each, so refute going on every branch; the relay renews "
    "and still ends. "
    "MapRegions: a carrying renewal begins no line of the pattern, and a beginning of a part is, as far as "
    "can be refuted, a beginning of the pattern or the end of a carrying renewal; keeping from some point on "
    "follows from keeping and from strong keeping, excludes degeneration and, on a single line, generation; "
    "with excluded middle the three regions cover, which in every model is exactly excluded middle; a line "
    "renewing once and then staying is in none of generation, keeping and degeneration and keeps from some "
    "point on; on a single line, deciding whether a point keeps from some point on decides whether a "
    "sequence ever holds (LPO), and deciding generation gives only WLPO. "
    "GrammarReadings: the corpus's definitions in the grammar: alteration read from the 墨经 and the "
    "荀子 is one form and is 成坏 along 缘; sameness in belonging is a class where each thing belongs to one "
    "and to one only, and otherwise need not be transitive; what returns abides; under a constant class a "
    "line with a past never ends going and, where a class is constant both ways, passes through (通), "
    "going and coming, what abides being a case, and constancy one way is not enough; continuation is "
    "neither identity nor mere difference; the conditioning occurrence "
    "ends under identity while the line continues under a coarser class. "
    "Grammar: for every carrier and relation, continuation is 缘 met with a class; beginning and "
    "abiding, abiding and ending exclude each other; the positions depend on the class, the same "
    "occurrence abiding under the one and beginning and ending under identity; a class constant under "
    "缘 never lets a continuation end; the core is the greatest symmetric constant relation inside a "
    "class and is a class; for a class, constancy is exactly closure of the coarse net; that every "
    "occurrence begins or has a predecessor, in every model, is exactly excluded middle; fission makes "
    "sameness intransitive; a flame of three moments continues under 'flame or not' and has no "
    "continuation under that class's core, where 'flame or not' and 'the same fuel left' need each other "
    "through the core, and in two flames the fuel left suffices where sameness of flame does not; for a "
    "class, the two-way core carries beginning, abiding and ending; ceasing is defined inductively on "
    "renewing into and excludes renewal without end. "
    "Rings: the core, and around it the instances (the Changes: Hexagrams, HexagramPlaces, "
    "HexagramCommuting, HexagramLaws, HexagramSites, HexagramSequences; PlaceTransitionNets) and the "
    "applications nothing in the core imports (Dispatch, GuardHorizon, ResponseLearning, Coverage, "
    "SeedReach, ScopedReach), held to the core's conditions (prelude only, empty axiom reports) and "
    "outside it by direction: no core module but the root imports a ring module, and no instance "
    "imports an application. "
    "World: one base, the run. The import tree starts at the foundation and Becoming.Frame (processes "
    "and their runs); the records of the one unfolding, Becoming.World, import the frame: Dependence, "
    "Web (Dependence Nat), Flow, Exchange and total over Nat and Prop, and World, one kind of relatum "
    "with its history, a run of the process admitting every step whose configurations are its webs "
    "and whose moves are its exchanges, so the world family is the standing-and-exchange reading of a "
    "run by definition, with no premise among the records. The labelled process and the frame are "
    "read from the world's side (Becoming.Labelled: the four splits, and the run "
    "readings of renewal, dependence, return and generation; Becoming.LabelledRoles: those of roles "
    "and dissipation; Becoming.ValuationFrames: the valuations of Metaethics and Significance read on frames; the other readings in the run and trace modules of the modules they read). "
    "Stock: for every process, balance at each step is balance along every course; where steps "
    "draw only from what is held, a course is executable exactly where it is covered, and run "
    "jointly with a registration exactly where the registration admits it and the stock covers it; "
    "repetition without end needs the return to cover the draw, and along every balanced run "
    "drawing without end needs replenishing without end; the stock along a run is a balanced Flow. "
    "Contacts: registration by agreement on data selects a value exactly where its address is in "
    "the data, and a change of data keeps every old selection exactly where it keeps the old data; "
    "a revision rule registers every failure exactly where it puts the failed address in the next "
    "plan, and a rule blind to what failed misses some failure at every plan once addresses are "
    "unbounded; two reference responses drive a two-valued channel to both targets exactly when "
    "they differ. "
    "LossMatching: for every Frame, strict loss matching composes and is monotone; a generative "
    "extension is a match by identity, so sufficiency of matching contains C; with losses listed "
    "once it is a strict order, and with content read as a class a match exists exactly when the "
    "better loses no more in each class and fewer in all; infinitely many losses allow a self-match; "
    "losing a common support blocks matching; a claim read at its time is settled from then on. "
    "ContinuingRevision: an actual failed undertaking forms the first reference apparatus; "
    "the same native operations then revise addressed methods, acquire references, install "
    "and succeed at every successor. The fuel is a stock: along every run at every yield renewal "
    "and success recur, with the return cut no unending run exists, and with fuel in reserve and "
    "yield as parameters the cycle repeats without end exactly where the yield covers its use of "
    "nine; the yield-nine witness keeps cumulative amounts and an actual infinite policy-restricted "
    "Run. Frozen methods, cut return, lost reserve and retired distinctions retain failures. "
    "Open productive support, succession, stable contacts and policy remain premises; "
    "no universal physical recurrence, basin, normative direction or closed-stock perpetuity. "
    "TimedResponse: native exchanges in temporal order bound when a difference can register. "
    "Before the answer time, common initial levels, balance, common present formations and response "
    "through past registration imply blindness outside timed propagation. The cone refines "
    "whole-course response; delayed arrival and ignored-signal witnesses preserve its limits. "
    "Discrete steps have no supplied physical duration; routes are necessary, not sufficient. "
    "RepairComparison is a peripheral shared-Frame application of LossMatching: a common repair "
    "law protects the two episodes of one life or the episodes of one, two or three other lives; "
    "between any two courses a match exists exactly when the better loses fewer episodes. Current "
    "support restoration retains historical losses. Distinct loss matches yield strict lower and upper "
    "anchors only under explicit complete-episode scope and sufficient-matching commitments; "
    "a backbone-disconnecting repair invalidates the match. No duration price or unconditional "
    "aggregation, full-recovery, normative sufficiency or global FR threshold is derived. "
    "Latency: routes counted by coupling links; from sources at S or later a route reaches a "
    "condition at t only within t - S links, so no answer a reader gives through its couplings "
    "differs by T unless a condition coupled into it lies within T - S links; attained at two links "
    "in Relay. "
    "FiniteCycles: for any relation on a list, every member has a predecessor in the list exactly when every "
    "member is reached from a cycle within it, built from the grammar's finite laws; Centers' returning reach is its case. "
    "WholeFlows: a flow summed along a grouping into wholes balances exactly where its members' flow does and "
    "feeds as the image of their feeding; a whole can feed itself where no member does, and support does not pass. "
    "MovingWholes: a covering label list bounds return under windowed predecessors, and a fixed "
    "classification whose classes stay together preserves a member path. "
    "JoinedInTime: on a finite list the existence of a uniform window for block reach is equivalent to the "
    "existence of one for ordered reach. "
    "WholesLasting: fixed wholes can sustain loops through complete turnover, and on a fixed balanced "
    "flow with dependent members and decidable condition equality the available uniform stock reductions "
    "characterize preservation of dependence under admissible re-levelling. "
    "WholesLastingChecks: passed balance and consumption apply the lasting laws to a summed flow, and "
    "support of positive givers identifies the unfed premise on the designated condition. "
    "FoundedWholes: resident deficit under the use, balance and stock bounds forces net import over the "
    "window, and crossings into every inhabited proper side characterize joining on the closed roster. "
    "FoundedWholesEnding: deficit under balance and backward persistence bounds activity by stock, with "
    "successive deadlines along a chain under donor confinement. "
    "NeededParts: under the listing, balance, activity, whitelist, stock and cap hypotheses, an "
    "indispensable giver class is characterized by a step with insufficient capacity after masking it. "
    "FoundedWholesCases: a four-part ring feeds into every inhabited proper side, while a single coarse "
    "flow can conceal distinct founding histories. "
    "FoundedWholesLimits: a founded pair can lose stock throughout its later window, and renewed activity "
    "can defeat a stock deadline. "
    "UnitsOfSelection: unique parental labels characterize composed descent on a distinct covering "
    "founder list. At a composed step with equal parent sizes, a common positive brood ratio, balanced "
    "member transmission and net within-parent selection balance, the verdict counts listed "
    "offspring-whole occurrences. "
    "GroupMixing: affine mixing, exact inheritance and a reproductive floor bound the change of spread "
    "among groups relative to whole spread. "
    "GroupReturns: at equal group sizes, a quadratic shared base and a linear private rate in group "
    "holding give two synergy terms, and pooling by parent group yields an inexact transmission balance "
    "under a common size scale. "
    "NormalEquations: finite lists of members and natural predictors with natural weights admit a "
    "positive-denominator spanned solution of all normal equations. Such solutions agree in relative "
    "positions on the listed members after cross-scaling. "
    "CovariationUnits: affine recounting on carried numerators scales covariation and spread and preserves "
    "the mean comparisons across a step at a common positive unit. "
    "SampledGenerations: under fixed-size sampling with a positive common whole, a binary reading with "
    "absorbing zero and a uniform positive chance of going from reading one to zero has geometrically "
    "decaying surviving share. Positive floors on both draw shares give a mixed-share floor for size at "
    "least two. "
    "SampledFixation: positive fitnesses and a positive common whole give finite-horizon fixation bounds "
    "and an exact size-two identity. "
    "LineageInflow: from a strict first increase the offspring-number reading forces lowering by an "
    "explicit horizon under balance, bounded inflow and the final census and standing bounds. "
    "LineageInflowCases: a unit-margin pool attains the stock bound, and varying its source reserve changes "
    "the last balanced transfer at fixed pool stock and selection. "
    "SelectionPaceCarriers: under exact transmission the resource bounds can be restricted to carriers, and "
    "bounded amounts admit a layer-by-layer inflow bound. "
    "StepsAhead: for positive exact counts under weak advantage, the appropriate one-sided bounds at strict "
    "steps characterize outgrowth and retention of a share. "
    "ReadingsSelected: given positive starts, exact counts, positive competitor offspring and common "
    "injective enactment, a follower of the enforced verdict outgrows the competitor exactly when the "
    "competitor departs arbitrarily late, provided its multipliers are bounded at departures. "
    "CatalyticDiagonal: a reversible catalytic auxiliary buffer obeys an exact diagonal impossibility against "
    "unheld updates (catalytic_compression_diagonal, VSimulation.no_catalytic_self_sim), forces step-wise "
    "dissipative drain (dissipative_drain_step_far), and yields an exact parity-free packing threshold 2 * r < δ. "
    "CatalyticBlockViability: multi-step catalytic return secures coinductive Gfp and LaxSim block viability "
    "(catalytic_block_gfp_viability, network_catalytic_block_gfp_viability) and isolates pure stride-1 vs. "
    "stride-2 separation on identical symmetric SlackDist.nat. "
    "Centers: two formations lie in one loop where each can affect the other at some remove; a "
    "formation's acts return exactly where its loop is closed under affecting, and then all it acts on "
    "lies within what it can represent, exactly with coupling by threshold only; loops only merge as "
    "exchange grows, and over finitely many formations with reach decided every reach holds a "
    "returning formation. "
    "ReferencePlan: acquired mismatch changes the next generated contact plan; fresh reference "
    "pairs, whose contacts use fuel, are checked and installed, then used in two actual "
    "policy-driven repairs without a reset of fuel; its fuel, revision rule and reference pairs "
    "are instances of Stock and Contacts. New installed selections reuse Revision. Frozen method, "
    "erased mismatch, insufficient fuel, constant channel and post-check drift retain failures. "
    "Local contact primitives, faithful return, stable binding and policy are supplied; no "
    "universal invention, attraction, chemical composition or evaluation is derived. "
    "Revision: all old selections remain expressible exactly when new indistinguishability "
    "implies old indistinguishability, with equivalence conditions explicit; this composes along "
    "actual traces. Retained observations differ from the latest apparatus. A supplied closed-loop "
    "Process, a registration process run jointly with its stock, reconstructs registration, "
    "replenishes the stock and changes its response; loss and exhaustion of the stock remain "
    "possible. Target, control preference and construction law are "
    "supplied, with no general formation or normative theorem. "
    "RegroupingSelection: pure adapters connect regrouping and revision on supplied content. "
    "Arbitrary Frame claim-status fidelity is exactly preservation of all status-based claim "
    "selections, without decidability. Fixed literal claims on any process separate this from "
    "selection preservation across configurations. No semantic identity or understanding follows. "
    "All requirement-profile selections survive grouping exactly where admission grouping is faithful "
    "on every level path; merging a required-level difference loses some old selection. "
    "No new process, executable selector, wisdom predicate or independent result is supplied. "
    "Regrouping: comparison uses one frame with the process unchanged. Grouping preserves inclusion; "
    "a coarse gain reflects a gain, but inclusion reflects and gains remain visible only under the "
    "named local fidelity conditions. For decidable requirements, all-level admission fidelity is "
    "exactly equality of minimum required levels. Transfer alternatives are generated, feasible and "
    "balanced under the same rest-law; regrouping hides their opposed gains. No normative axiom, "
    "unique individuation, or joint-feasibility claim is supplied. "
    "Spine: a Frame is the core Process with realized claims; runs, reachability, invariants and new "
    "realization are defined through the core Trace; the visible scope of an inquiry is the set of "
    "configurations its actual executions reach, and a sound policy secures its goal there. "
    "ReflexivePrediction: a published prediction read by the response is right exactly where the response leaves "
    "it; none is right where the response moves every value, whatever the predictor reads; on the chain 0 to n, "
    "under a response mapping it into itself and keeping its order, repeated publication from zero is the least "
    "right prediction by step n. "
    "Recurrence: with no premise and no decidability, a list holding the first l.length + 1 values "
    "of a sequence holds two equal ones, so a sequence that never revisits has no list holding it; "
    "a quantity that never falls and rises across every change stops change within finitely many "
    "configurations; under a determined law a lost possibility stays lost and merged configurations "
    "stay merged, and where a list holds every configuration, merging nothing, every configuration "
    "returning and every configuration reachable at every step are one, a rise along an orbit needs a "
    "merge and a merge loses a possibility for good, while counting on and counting down separate "
    "the three in an open world; keeping its history every law merges nothing, never returns, "
    "cannot have its beginning again and has no list holding it, and within finitely many "
    "configurations two histories share one present from every step on. "
    "Diagonal: a family of registrations indexed by what it reads says no gap of a map moving every "
    "value, and one saying every reading gives every map a value alike with its image; a claim is "
    "never alike with its negation, so no family of claims says every reading and no frame realizes "
    "every pattern of claims about its own configurations; with equality of values decidable, "
    "completeness is exactly all values being equal; a registration keeping what it says and next "
    "saying its gap is incomplete at every step, says no later gap earlier, has no two gaps alike "
    "where likeness is transitive, never returns, and holds its gaps in no finite stock where "
    "likeness is symmetric and transitive, and such an unfolding exists on Bool; revision by a map "
    "moving every value never rests, and the two-valued negation returns every two steps. "
    "Context: registrations in contexts glue at a configuration exactly where any two contexts "
    "registering a claim agree, each claim having a context; a frame of context-free claims fits "
    "exactly where they glue at every configuration, while the frame indexed by context always fits; "
    "where possibilities are local and admit no context-free reading no respecting configuration "
    "glues, and no frame of context-free claims fits a world with one respecting configuration; a "
    "whole lies within what its restrictions glue to, restrictions are local, and possibilities with "
    "no context-free reading, where some context allows something, are the restrictions of no whole; "
    "Specker's three boxes and the Mermin-Peres square admit no context-free reading, no context "
    "forcing a claim. "
    "Quantum: the nine two-qubit observables of the Mermin-Peres square, as integer matrices, each "
    "square to the identity, commute along each line and anticommute off it, and multiply along a "
    "line to minus the identity in the third column and to the identity otherwise; the values a "
    "nonzero vector shows jointly on a line have the line's parity and are a possibility of the "
    "line, every possibility is shown by an explicit vector, and no assignment to the nine cells is "
    "shown jointly on every line. "
    "Renewal: a run read through observables of conditions is one relational unfolding; an observable "
    "that never rises from some step on falls only finitely often, with depletion, recurrent renewal "
    "under a natural-number rank and unrenewed drawdown as its cases; in one process from one "
    "configuration one run renews and another consumes. "
    "Dependence: which conditions a formation depends on, at what level, and which it draws on may "
    "change from step to step; constant dependence recovers the static reading exactly; every met "
    "dependence is kept or broken across each step; consumption as inherited admits a requirement "
    "never met, which consumes its condition with no break; where activity needs current support, a "
    "formation still active after a loss without return has weakened or dissolved its dependence, and "
    "with fixed dependence it is no longer active, both contrapositives of that premise; these "
    "outcomes are neither exhaustive nor exclusive, and in one process from one configuration a break "
    "of the same dependence, read at the start of its step, is followed by an ending, a transformation "
    "and a restoration; an event is within renewal when its step keeps every dependence on the "
    "conditions it participates in, breaking when it draws on a condition at a step that breaks a "
    "dependence on it, and undermining when it draws on a condition at a step after which the "
    "condition is below both the present need of a dependence on it and a need of that dependence "
    "met at some step of its tenure, so that a level from before the dependence held and a "
    "dependence never met at its own need do not count, falling short only of a need grown beyond "
    "what was met is not undermining, a draw below a need that was met undermines after the need "
    "has grown, and a dependence that lapses for one step starts a new tenure; breaking is "
    "undermining, drawing after a loss can undermine without breaking, and "
    "drawing that changes no level can undermine; the stepwise and whole-run readings include "
    "different events in both directions; the lemmas on natural numbers the layers share are "
    "stated here. "
    "Restoration: a dependence is restored within p steps when it is met at one of the next p; renewal, "
    "renewal within one step, within p, restoration and non-consumption are ordered, and consumption is "
    "exactly a dependence that is never restored; renewal within one step does not imply renewal, and "
    "cycles of length zero are degenerate; a seasonal condition is renewed within two steps and "
    "not one; a recovery can slow without bound, restored always while no cycle bounds it; over "
    "cycles of two a dip is included, and an escalation undermines for every cycle. "
    "Horizon: for every horizon two runs of one process agree up to it, drawing beyond renewal with "
    "every event within renewal, and afterwards one renews and the other consumes; a reading decided "
    "by a finite prefix that includes every renewing run includes a consuming one; the renewing run "
    "itself draws beyond renewal before the horizon and the whole-run reading includes it; a reading "
    "of amounts per step is fixed by the history through the step and withholds every such draw; "
    "the formation-level cycle readings are not fixed by any finite prefix; and the same holds in "
    "the support-gated law, whose renewal stops below support. What a finite history refutes is "
    "proved as the case of runs of the laws of points of Ideals, a run read as the ideal of its "
    "stretches. "
    "Ideals: a history read off its finite stretches is an ideal of their order; a refutable reading "
    "of points holds, up to double negation, where a point adheres, and what adheres is closed; a class "
    "of ideals is closed exactly where it is the class within a lower set, its content; a refutable "
    "class is closed, and a closed class refutable, each up to a step that, asked of every order and "
    "class, is exactly double-negation elimination; the least closed hull, avoidance and a lower set's "
    "order; the ideals are directed-complete, compact exactly at finite histories, a monotone map "
    "extends continuously and uniquely, and a compact basis that generates fixes its completion. "
    "HistoryIdeals: a run is the ideal of its stretches; the laws of Ideals are read on the histories "
    "of every process; "
    "adhering is the least closed class, with no double negation; a reading of runs holding every "
    "adhering run is made of tests on stretches; asked of every process, a refutable class is closed, "
    "and a closed class refutable, each exactly under double-negation elimination, and a refutable "
    "reading holds at every adhering run exactly under it; avoidance, a lower set's own histories and "
    "the completion at runs; a history that settles, or goes on with its stretches picked, is a finite "
    "history or a run, and telling which on cut histories is the limited principle of omniscience; a "
    "history's ideal lies below another's exactly where it is a prefix of it, and for the process of "
    "all sequences the runs' histories are the infinite histories of words; prefix-closed languages "
    "give closed classes of histories. "
    "Verification: a class of histories is open exactly where it is the class meeting an upper set "
    "of stretches, fixed by its finite histories, and exactly where it is verifiable, with no premise; "
    "refuting is verifying the complement, and the step back is, asked of every order, double-negation "
    "elimination; every reading is its hull met with its remainder, the largest such part, refuted by "
    "no finite stretch and dense where it is decided whether the reading can still hold at each "
    "stretch, the disjunctive remainder dense, asked of every process, exactly under excluded middle; "
    "what a stretch finds against a reading is what it finds against its hull, and a practice keeping "
    "verdicts within a favoured reading, never refuted by the record, exists exactly where that "
    "reading is dense. "
    "Joint activity: withholding a formation's part with the same move taken, which must still be "
    "available, the loss is kept or broken; when with any single part withheld the same move still breaks, no part alone makes the "
    "difference; from one configuration a lone drawer's part makes the difference under a calm move "
    "and the loss is overdetermined under a shock; with the shock written into the step relation "
    "of one move the move does not determine the step and the loss is overdetermined though the "
    "calm outcome would keep the dependence, and a move no withheld configuration can take makes "
    "no part decisive; when the move determines the step and can be taken with a part withheld, "
    "and the dependence still holds and is met there, either the part makes the difference or the "
    "same move still breaks the dependence; in one process a drawer's part makes the "
    "difference with one other drawer and not with two, while the relational reading counts it "
    "consuming in both; a drawer taking exactly the renewal makes no difference and still "
    "undermines; drawing beyond renewal at every step consumes the condition, the first event "
    "undermines for no positive cycle, with every draw before any step withheld the condition is "
    "still consumed, and at the breaking step drawing nothing keeps the dependence. "
    "Experiment: along a run, relative to determinacy, the record up to a step fixes what a move "
    "does at a configuration exactly where the run has taken that move there; a determined "
    "process retargeting an untaken move has the same run, so what one's own act would have done "
    "otherwise is fixed only where the configuration returns, and a run that never returns, as "
    "one keeping its history never does, fixes no move other than the one it takes; read through "
    "a projection the step factors through into a determined process, one occasion fixes the "
    "outcome at every configuration in its class, and within finitely many projected "
    "configurations the projection returns; a wrong projection fixes a difference between moves "
    "that make none, is never refuted where the moves follow what it leaves out, and is refuted "
    "where they vary against it. "
    "Mechanism: a projection of configuration carries a determined law exactly where configurations "
    "alike under it go alike under it, the image of the step being the least process the step factors "
    "through; what the step does not depend on is re-absorbed in one step, Capture's rule holding the "
    "outcome being the instance with the rule as the projection; a system changing its own rule is one "
    "determined process on the joint configuration, the state having a law of its own exactly where "
    "the rule makes no difference to it; a law through a projection is not fixed where not yet taken; "
    "the standard model x' = F(x, u, e) is a determined process whose move is the input and the noise, "
    "an intervention is a move not taken and noise a move not represented, the model with the noise "
    "forgotten being determined exactly where the noise makes no difference. "
    "Unfolding: read with the move inside the configuration a process has the same runs, the law "
    "leaving the next move open and determined exactly where it is with moves as labels and one move "
    "wherever it steps; with the move formed within by a policy, runs from one configuration agree; "
    "a shared move couples the parts of a synchronized product; a world balances exactly where its "
    "standings run by the law of exchange with its relata's exchanges as moves, the exchange fixing "
    "the standings from a beginning and the standings not fixing the exchange; every history is a "
    "run of the law it shows, the least law it is a run of, determined exactly where the history is "
    "consistent, a law can have a step and no run, a revisiting history shows a law admitting a run "
    "it never took, and a kept history shows a law admitting only it; a frame along a run is a world "
    "whose relata are its claims, novelty being arising; configurations are alike where a "
    "bisimulation relates them, an equivalence with no quotient, and alike ones pass the same tests; "
    "determinacy up to likeness passes along likeness while determinacy as equality depends on names; "
    "a description makes sense where it identifies exactly the alike configurations, and then carries "
    "a law where the frame is determined up to likeness; under a determined law likeness is the same "
    "registered future; under the law of exchange standings are alike exactly where they agree "
    "pointwise. "
    "Histories: the law a family of histories shows is the least law admitting each of them; a "
    "family is the family of some law's histories exactly where it holds every sequence made of "
    "its own steps, and of a determined law's exactly where it is also consistent; two laws admit "
    "the same histories exactly where they have the same live steps, the dead end's step not "
    "being live, and have the same finite histories exactly where they have the same steps; where "
    "both frames are determined up to likeness, configurations are alike exactly where they pass "
    "the same tests, the same courses open and the same claims realizable after each, while a "
    "frame choosing after its first move and one choosing at it pass the same tests and are not "
    "alike. "
    "Branching: for every process, a configuration returns exactly where its own course can have "
    "it at the next step, and every configuration returns exactly where every region the process "
    "never leaves keeps every possibility of its own; a configuration that returns can be had at "
    "every step and has a run that never loses it; keeping every possibility does not give "
    "returning, merging nothing gives it along a run listed within finitely many configurations, "
    "and a merge need not lose a possibility; every process necessarily draws exactly what does "
    "not return, and possibly drawn is losing oneself on some course, which allows return on "
    "another; under a determined law each notion is R6's or P67's; determinacy is determinacy up "
    "to likeness where the claims name the configurations, theorems on how configurations relate "
    "hold up to likeness, and retargeting one of two alike configurations, an unregistered past "
    "and an unregistered description need equality; where a rule keeps itself its region is "
    "absorbing, and where the next configuration depends on the rule alone a perturbed state is "
    "drawn into what the rule holds. "
    "Listing: A list can be listed once exactly where identity among its members is decided "
    "(`listsOnce_iff_decided`); its number of members is unique and exists exactly then. "
    "Refutation laws need no such premise. Fixing every list's number up to relational "
    "indiscernibility in every world is equivalent to excluded middle "
    "(`World.numbers_indiscernible_iff_em`). Reading by occurrence keeps amounts and local laws "
    "without tracking occurrences across steps. "
    "Stuttering: Stuttering keeps the premises, stretch totals and recurrence, while rates and "
    "reserves counted in steps depend on the reading. Reordering: for a given footprint containing the "
    "exchanges, commuting unjoined neighbouring exchanges keeps every premise and reaches exactly "
    "the renumberings preserving the partial order of joined exchanges (`Footprinted.sorts_iff`, "
    "`Footprinted.converse`). IdleRemoval: removing idle steps keeps premises, censuses and totals. "
    "OneStep: A pattern of one step is realized by a world exactly where it obeys the law of "
    "every step and the law of each named local condition (`OneStep.every_iff`, `OneStep.laws`); "
    "nonzero taking needs a taker and nonzero giving a giver. Givers, capacity and activity are "
    "characterized exactly. Runs on one family add chaining; for families chosen step by step, "
    "running down adds continuity counted at positive levels (`OneStep.step_runsDown_iff`), "
    "strictly weaker than tracking positions. "
    "Weighted: Given weights with their laws and finite lists of moves and configurations, the "
    "sum of histories over a finite horizon is exactly stepwise transfer (`Weights.sum_courses`). "
    "Possibility is the core's trace relation, and counting preserves possibility. For a "
    "description with representatives, exact preservation at every horizon is exactly one-step "
    "lumpability (`Weights.lumped_iff`); truncation, cancellation, unkept memory and loops have "
    "explicit boundary witnesses. "
    "Transmission: Transmission is exactly inheritance with a need bound "
    "(`Flow.transmitsWithin_iff`); where no dependence was held before, inheritance is the "
    "forming law, while the general forming/holding split uses decidedness. Dropping one "
    "dependence of a giver keeps the other premises and breaks binding transmission "
    "(`World.drop_but`). Under the named finite, balance, dissipation, embodiment and support "
    "conditions, a reading of drawing together with drawing being depending derives transmission "
    "(`World.transmitting_of_drawn`). "
    "A dependence forms anew exactly where the descendant depends on what its giver did not draw on; the reading of drawing is inheritance with the givers drawing what they pass on. "
    "Where depending and drawing part at the giver, its holding alone decides inheritance against "
    "forming anew; under the reading of drawing a dependence forms anew exactly where the giver drew "
    "on what it did not depend on, and in a balanced flow nothing comes to depend on what no "
    "participant drew on. "
    "Succession: `Successive.relay` gives a balanced, dissipative flow in which only active "
    "formations give, the pool is fed at every step, and each source participates and is active "
    "at its own step only. Continuing to be fed needs no source formation to recur. This advances "
    "continuing-self-fed-from-beyond and is not a separate result. "
    "OrderNormal: For a symmetric joining relation and a finite stretch of naturally named "
    "exchanges, arrangements are reachable exactly where they orient joined pairs alike. Decided "
    "apartness for distinct exchanges gives a lexicographically least, idempotent normal form; "
    "reachability is agreement of forms, and a natural-number-valued complete invariant compared "
    "on the finite stretch needs exactly that decision. Every reordering with split sides "
    "preserves activity and standing census existence both ways; arbitrary commutation preserves "
    "it forward. Decided idleness at every step and relatum gives the least containing footprint, "
    "whose joining and order are contained in every containing footprint’s. With decidable "
    "equality of relata, existence of a least Boolean containing footprint is equivalent to "
    "decided idleness. The normal form depends on names and a finite stretch; no unnamed, "
    "Foata-layer or unbounded form is supplied. No decision is derived for actual worlds and no "
    "concrete undecidable-idleness world is given. The sides of reordering remain supplied; "
    "continuous-time correspondence remains open. The readings are the AI’s, pending Ren. "
    "Attraction: for every determined law, with no premise, a configuration is drawn into an absorbing "
    "region exactly where it does not return, and what is drawn in never comes back; what can be had n "
    "steps on is absorbing and every possibility lost by step n is drawn into it; of two merged "
    "configurations not both return; within finitely many configurations attraction is merging and "
    "what returns draws in everything else, while counting on draws without merging; under any "
    "process, once inside an invariant region what lies outside cannot be had again, and leaving a "
    "region needs a move that does not keep it. "
    "Within m configurations every course enters what returns before step m; courses that meet form basins, each with one cycle where configurations are finitely many. "
    "Substitution: in the support-gated law, a focal formation that can substitute an alternative "
    "condition stays active, transforms its dependence at a step that can be found, and consumes, "
    "while the sustaining formation ends; a concrete law meets the premises, and there the stepwise "
    "reading includes the focal formation at every step but the one at which the sustaining "
    "formation loses support; in another law of the family it is withheld at two steps, until it "
    "switches. "
    "Arising: a formation arises when it is inactive before a step and active after it, and "
    "arising is unceasing when some formation arises at arbitrarily late steps; an event "
    "depletes a finite family when at each of its steps at which no condition of the family rises "
    "one of them falls, which says only that some condition of the family changes at each of its "
    "steps; a finite family none of whose conditions rises from some step on is depleted by only "
    "finitely many events; so where arising depletes such a family, unceasing arising makes "
    "some condition of it rise at arbitrarily late steps, and, every rise being made by a "
    "formation renewing it, renewing activity recurs; a formation lowering such a family at each "
    "active step is active only finitely often however it substitutes; if a quantity never rises "
    "and every arising lowers it, arising is not unceasing, while a closed cycle whose total "
    "stays constant sustains unceasing arising; a flicker depending and drawing on nothing "
    "arises unceasingly, each arising depleting an unrelated tide; a tide renewed by the moon "
    "rises at arbitrarily late steps while nothing arises, and drawing what is renewed keeps every "
    "dependence while nothing arises; arising on a consumed condition ceases; and a formation "
    "arising again and again on a renewed condition meets every premise, each arising coming at a "
    "rise, while the stepwise reading withholds each of its arisings and the reading over cycles of "
    "two includes it. "
    "Flow: when every change of a condition's level is what the formations taking part take and "
    "give, the family's total plus its uptake equals its total before plus its replenishment, over "
    "a step and over any stretch, every rise is made by an active renewer, and every fall is "
    "taken from, by an active formation drawing on it where only active formations take; "
    "positive uptake at "
    "arbitrarily late steps needs replenishment at arbitrarily late steps, so when formations "
    "taking from the family at their first active step arise at arbitrarily late steps, formations "
    "replenish the family at arbitrarily late steps, and so they do for a constant consumer with "
    "nothing arising; over any stretch from which at least K formations take, the family is "
    "replenished by at least K per step less its stock at the start, and with each formation "
    "giving at most a fixed amount the renewers grow in the same averaged sense; so generation that is more without end, with ever more formations taking "
    "from a finite family from some step on, needs replenishment that no eventual bound bounds "
    "and, each formation giving at most a fixed amount, renewers that no eventual bound bounds, "
    "who can still be absent at infinitely many steps; renewers and growers arising at every step "
    "meet these premises with a level that never rises, so that arising there does not deplete "
    "the family in the net sense; the unceasing oscillator is not more without end; and in a closed "
    "cycle each formation gives back what it takes, the total never changes, and generation is "
    "more without end with as many renewers as takers; every rise of a condition is given to, "
    "so a rising condition replenishes every family containing it, and where members of a "
    "family rise at arbitrarily late steps its replenishment recurs, whatever is taken; a "
    "condition coming to stand, its level zero before a step and positive after, rises and is "
    "given at least its new standing, and a condition can rise at every step without coming "
    "to stand. "
    "Change: with no premise about an unfolding, a determination comes to be across a step where "
    "it fails before and holds after, and ceases to be where it holds before and fails after; a "
    "formation arising and ceasing, a dependence forming and dissolving and a condition coming to "
    "stand and ceasing to stand are this one change; a decidable determination that ceases at no "
    "step from some step on holds on; with excluded middle as a hypothesis, a determination "
    "not holding at arbitrarily late steps fails from some step on, a determination that holds "
    "and ceases at no later step holds on, and one that fails and comes to be at no later "
    "step keeps failing, with no decidability; the limited principle of omniscience is stated, "
    "every Boolean sequence having a true or being false throughout; a formation stays supported where each dependence it has it "
    "had before, at no greater need, on a condition standing no lower; over any stretch an amount "
    "at the end with everything it fell is the amount at the start with everything it rose, and "
    "so for the total of a finite family with the rises and falls of its members; since no amount "
    "falls below zero, a finite family falls over any stretch by at most its total at the start "
    "more than it rises, so members falling at arbitrarily late steps rise at arbitrarily late "
    "steps, which for one amount is the law that an observable never rising from some step on "
    "falls only finitely often, and with the amounts bounded the family rises by at most its "
    "bound per member more than it falls, so rising at arbitrarily late steps needs falling at "
    "arbitrarily late steps; so in a finite family of decidable determinations the members "
    "holding at the end with those that ceased to be are those holding at the start with those "
    "that came to be, comings and ceasings over any stretch differ by at most the number of "
    "members, and coming to be recurs exactly when ceasing to be recurs: given decidable "
    "activity, the members of a finite family of formations active at the end with those that "
    "ceased are those active at the start with those that arose, they arise at arbitrarily late "
    "steps exactly when they cease at arbitrarily late steps, and with finitely many formations "
    "arising recurs exactly when ceasing recurs; with "
    "no premise at all, conditions of a finite family come to stand "
    "at arbitrarily late steps exactly when they cease to stand at arbitrarily late steps; ever "
    "new formations can arise with none ceasing while a level rises at every step and never "
    "falls, and formations all active at the start can cease one after another with nothing "
    "arising. "
    "What ceases to be is the coming to be of its negation, and back where the determination is stable. "
    "Population: a census lists the formations active at each step, each once; if more are active "
    "after a step than before, one arises across it, and a census growing without bound makes "
    "arising unceasing; under a census, with each formation taking part in a flow listed once "
    "and only active formations taking, more without end makes the active formations grow without "
    "bound and arising unceasing, and the expansion and the cycle meet all these premises; the "
    "unceasing oscillator meets these premises and is not more; without a census every formation of an "
    "infinite family can be active from the start and more without end comes with nothing "
    "arising, with takers that are never active the same holds under a census, and so it does "
    "with one formation listed many times in the flow; ever more formations can draw on a "
    "condition while the flow records no taking; under a census, ceasing at arbitrarily late "
    "steps needs arising at arbitrarily late steps, not conversely, and with at most B "
    "formations active at each step from some step on arising recurs exactly when ceasing "
    "does; both hold of any determination whose holders are listed at each step, read of "
    "activity, dependence and standing, and follow from the census balance: over any stretch "
    "the list at the end with what ceased is the list at the start with what came, so ceasing "
    "recurs exactly when from each step some later list falls short of the list at the start "
    "with what came between; the bound need only return within some number at arbitrarily "
    "late steps, and where the list grows without end ceasing recurs where the comings outpace "
    "a bound on it; the recurrence laws need only an inequality across each step, a count ending "
    "with what it loses at most where it started with what it gains having losses recurring "
    "only with gains recurring, and conversely where the inequality runs the other way and the "
    "count is bounded from some step on; across each step some members are kept, with those "
    "ceasing making the list before and with those coming the list after, and every tally of "
    "this form is counted by a queue whose members join at the back and leave from the front, "
    "so a property of the counts respecting their values at each step holds of every listing "
    "exactly when it holds of every tally, the counts some listing has being exactly the "
    "tallies; the tally is the balance with no more ceasing across a step than were listed "
    "before it, and none listed with one ceasing and one coming at every step balances and is "
    "no tally; B bounds the change of counts from a step when at every later step the count "
    "with the steps of change since stays within B, a change bound from a step being a larger "
    "one from the first, and within a change bound change does not recur, while a step after "
    "which nothing changes, for every count with a change bound from the first step in which nothing "
    "joins an empty queue, would give the limited principle of omniscience. "
    "Persistence: for any holding predicate, keeping its names fixes classes of formations "
    "holding throughout; a held census instantiates both continuation recurrence laws with their "
    "separate no-split, no-merge, boundedness and decidability hypotheses. A world under "
    "re-identification balances exactly where its one-to-one continuation lies within "
    "conservation, with no additional hypothesis; in a balanced world conservation is equality of "
    "standing after the step and agrees with exchange likeness. With decidable equality, "
    "identity, arising and ceasing fixed by all balanced re-identifications have exact "
    "conservation criteria. Distinct standings fix classes. Hibernation, Dormancy, Seed, Sleeper, "
    "Shuttle and Lineage separate the holding readings, show the mixed census failure and bound "
    "the identity claim. "
    "ContinuedClasses: read along what continues an event through a continuation, renewing holds "
    "exactly where the event's relations are renewed and renewing holds along every formation "
    "continuing it, so renewing passes into every branch of a split, and consuming holds exactly where "
    "the event draws on a consumed condition or consuming holds along a formation continuing it, so "
    "consuming along a merged formation is consuming along every formation merged into it; the two "
    "exclude each other; carrying the continuation through a re-identification leaves what continues "
    "what and both classes unchanged; where each formation continues itself and is always active "
    "they are the name classes; in MergeClass a formation renewing as named consumes along a merge; "
    "tenure and undermining read along a continuation are the named ones where each formation "
    "continues itself, are unchanged by every re-identification carrying it, and more links never "
    "remove undermining or consuming; where two relata stand alike after a step of a balanced world, "
    "a balanced naming continues the one as the other; widening across a stretch read along a "
    "continuation is widening as named where each formation continues itself, is unchanged by every "
    "re-identification carrying it, and is harder to exceed with more links, so in Bud a stretch that "
    "widens by name adds nothing along a bud. "
    "WorldRepresentation: the World as a model of the grammar both ways, and where amounts fail. Every "
    "re-identification is a one-to-one correspondence of the occurrence model's name-free part (the same-step class, "
    "conservation's step, activity, standing and presence as partial identities, five relations within a step), so "
    "each listed term read there is fixed; recurrence is a statement at the model through the names; the relational "
    "part ranges over everything, conservation is exactly a relation of its form, labelled by standings, and what "
    "amounts induce is decided; the model does not determine standings, balance is not determined by the web and the "
    "signs of exchange, conservation is never identity on the predicates of Nat, and a line of falls ends, a "
    "condition of the World's image and not a law of the grammar. "
    "UnreadStandings: what the occurrence model leaves free in the standings. Through nine of the relations it "
    "selects, with falling and the order of standings added, each reading amounts only through sign, comparison "
    "in one unit and conservation's equation, a world counted in a unit k times finer, k positive, balances "
    "exactly where the world does and agrees with it on every such relation, each carried by the identity "
    "correspondence, so for k other than 1 no reading of them keeping pointwise agreement returns the standing at an "
    "occurrence of positive standing in both; in still worlds every relabelling keeping sign and order keeps them, standings "
    "1, 2 and 1, 4 agree with no common factor, and so no reading returns every world's standings even up to a "
    "unit. "
    "UnreadUnderExchange: two worlds meeting every premise, in each of which a formation takes from a condition, "
    "agree on every such relation with no common factor, so no reading returns the standings up to a unit on any "
    "class of worlds holding both. "
    "ProcessRepresentation: processes in the grammar both ways. A process is exactly its relations, one per move, "
    "by definition, and its steps their union; so a property of relations shared by relations alike pointwise holds "
    "of every process's steps exactly where it holds of every relation. Every relation is a process's steps and every "
    "class a frame's class of claims. The model with the move inside recovers the process on its fixed carrier, its "
    "image exactly the relations leaving the next move open; a renaming relating two processes is a correspondence of "
    "these models carrying the steps and the classes of the same move and the same configuration, and from a "
    "configuration and a move every such correspondence is a renaming relating them, while neither class alone "
    "suffices and with no move or no configuration a point is needed; a renaming keeps traces with the word renamed, n "
    "steps, reach, returning, invariants, determination, merging nothing, going alike and going on. A trace "
    "is passing through the moves' relations along its word; factoring through a map is the image of each move's "
    "relation lying within; a run's configurations carry the line of steps into the steps, exactly so with the move "
    "inside; going on along some branch is lying in a family that keeps moving, a line from it exactly dependent "
    "choice and within finitely many configurations a line with nothing chosen; the steps forget the moves. "
    "ModelStatements: definitions and model laws stated at the grammar's models. Twenty central declarations that "
    "rest on no shared law's anchor are each stated at a World's occurrence model, a process's model of its moves' relations or "
    "the row's own carrier, every term a relation of the model, a named comparison of its given amounts or a supplied "
    "parameter, and each is proved through its row: support and dependence are inclusions in the needs met, renewal "
    "an inclusion in the kept relation, undermining drawing into an undermined dependence and transmission two "
    "inclusions; relational neutrality is a closure; withholding all parts is passing through their withholdings in "
    "turn, and an origin is what passes in along the copying relations; a finite reading, a selection through the "
    "data, a free class, a coupling's bound and an optimum's drive to the least level are read on their carriers. "
    "Identity: re-identifying formations one to one at each step leaves every step's levels, "
    "activity, dependences and drawing unchanged; a renaming preserves the readings that follow "
    "a formation, and every re-identification preserves support, keeping and breaking, the class "
    "of every condition, whether activity needs support, being within renewal and breaking at "
    "each event, what a flow takes and gives, the counts of takers and renewers, so more without "
    "end, a census of the active formations and that only active formations take, so that under "
    "a census more without end makes arising unceasing under every re-identification, as in "
    "the expansion; exchanging names at odd steps turns a renewing and a consuming formation into two "
    "consuming, removes undermining after the first step and makes formations arise without end, "
    "and arisings made by naming alone can meet every premise of the recurrence of renewal; "
    "keeping the names of continuing activity makes no arising and keeping those of continuing "
    "dependences removes no undermining, while succession, joining a formation that ends with one "
    "that begins then or later, can hide arising in a lineage and make drawing after a predecessor's "
    "loss undermine a living successor, both namings keeping continuity only one way; kept both ways, "
    "continuity preserves arising and undermining exactly and excludes a join at a single step, "
    "and joining across a dormant step still changes which formation renews and which consumes; "
    "under a census, with each formation taking part listed once and only active formations "
    "taking, under every continuation in which no formation continues as two, every "
    "re-identification and a continuation with merges among them, more without end makes "
    "formations arise at arbitrarily late steps, a decidable continuation giving the "
    "decidability this asks; on the expansion, whose formations never end, a merge comes with a "
    "persisting formation re-read as arising at every step, while where the merged formation "
    "ends what arises under a merge is exactly what is new; without a census it does not, with "
    "new formations budding from one "
    "already there it forces no arising, and a single split need not defeat arising, so no split "
    "is sufficient, not necessary; across one step it is exact: whatever formations are listed "
    "before and after "
    "the step, more forces arising under a continuation exactly when no formation continues as "
    "two, and under every continuation without splits it is forced exactly when more formations "
    "are listed after the step than before; under a census, with a formation ceasing under a continuation when "
    "continued by no formation active after the step, the active formations after a step with "
    "those ceasing are at most those before with those arising when no formation continues as "
    "two, at least when no formation continues two, and exactly with neither, as for each "
    "formation continuing only itself, so ceasing recurring needs arising recurring under every "
    "continuation without splits and, with at most B active from some step on, arising "
    "recurring needs ceasing recurring under every continuation without merges, and one web of "
    "two formations at each step read as budding and as joining shows each condition needed; "
    "a lineage named beside its members is active at every step "
    "while they arise without end. "
    "Wholes: a formation is the whole of some parts when it is active exactly while some part is, "
    "a coincidence of activity by which every formation is the whole of itself and two formations "
    "always active are each the whole of the other; a whole arises only as some part arises; "
    "parts covering every step from some step on, none active at two steps d apart, have a part "
    "arising within every d consecutive steps, a bound attained by members working in shifts and "
    "met by two members arising again and again, and parts covering every step from some step "
    "on, each of whose activity ends, with the active ones listed, arise at arbitrarily late "
    "steps outside every finite list of parts; a whole active at every step from some step on is "
    "covered by its parts; "
    "with a part that never ends, or infinitely many parts active at once, it persists while "
    "nothing arises, and parts arising without end may leave the whole inactive between them; "
    "parts each of whose activity ends, with the active ones listed, none arising from some step "
    "on, are all inactive from a later step, so their whole ends; a whole of such parts, its parts "
    "arising only where they then depend on some condition of a family at a need of at least m, "
    "the family's renewal gated on it, with balance, only active formations giving and activity "
    "needing support, after n steps of excess of the family's uptake over its replenishment from a "
    "stock below n + m has no part arising from then on and ends, the one-condition form its "
    "family of one; a lineage of members each arising where the condition stands at its need, "
    "drawing two where its members give one, meets every premise and ends, and taking within what "
    "they give it is active at every step, as it is with a part that never ends or with members "
    "arising without depending on the drawn condition. A formation active exactly while every part is "
    "ends as soon as one part ends, persists exactly while every part does, and, with some part, is "
    "active at the steps the whole of some part is exactly where the parts are in step; the grade of "
    "listed parts, counted where their activity is decided, gains what arises and loses what ceases "
    "across a step, so a formation active exactly where the grade is at least j arises and ceases only "
    "through a listed part, at j one the whole of some and at the number listed the whole of every one, "
    "and the whole is diminished exactly where the whole of some is active and the whole of every one "
    "is not; a house of three rafters, one taken, is diminished and does not stand. "
    "Parts arising within every d steps and each lasting d steps carry the whole. "
    "Dissipation: a family is closed across a step when no formation taking part exchanges with "
    "a condition outside it, and is dissipated on when every formation taking part gives it no "
    "more than it takes from it and less when it takes; in a balanced flow a family dissipated on "
    "falls across a step by at least its number of takers, its takers over all later steps number "
    "at most its stock, and taking from it does not recur; so under dissipation on every closed "
    "family without repetition, a finite family from which formations take at arbitrarily late "
    "steps, and every finite family without repetition containing it, is open at arbitrarily late "
    "steps, more without end, the unceasing arising of takers and one eater kept up with nothing "
    "arising being such taking, and with finitely many conditions in all taking does not recur; "
    "a step is enclosed when some finite family without repetition is closed across it, as when "
    "finitely many conditions are all there is, and under dissipation a formation that gives "
    "takes more than it gives over every closed family without repetition, so across an enclosed "
    "step giving needs uptake, while where no step is enclosed dissipation holds vacuously and a "
    "renewer can give taking nothing; a step is enclosed around a family when a finite family "
    "without repetition containing it is closed across it, as every enclosed step is when "
    "equality is decidable, and under dissipation a finite family from which taking recurs and "
    "which is enclosed around from some step on draws in: at arbitrarily late steps a formation "
    "gives to it and takes from beyond it; a source burning a fresh fuel at every step and giving a "
    "pool less than it "
    "burns, while ever more growers take from the pool, meets these premises, with the growers "
    "depending on the pool under a census as well, every step being enclosed and the pool drawing "
    "in the fuel; the flows of the earlier witnesses in which "
    "taking recurs on one condition are not dissipative; a member of a family dissipated on "
    "rising, as in coming to stand, lowers its stock, so members of a family dissipated on from "
    "some step on neither rise nor come to stand at arbitrarily late steps; under dissipation a finite family without "
    "repetition whose members rise, as in coming to stand, at arbitrarily late steps is open at "
    "arbitrarily late steps and, enclosed around from some step on, draws in, and with finitely "
    "many conditions in all none rises at arbitrarily late steps; across a step dissipated on, "
    "a family's members fall by at least as much as they rise and by one more for each formation "
    "taking from it, so a formation taking from it makes a member fall whether or not another "
    "rises, an event at whose steps the family is dissipated on and taken from depletes it, and a "
    "member rising comes with another member falling across the same step, so that under "
    "dissipation a member of a family without repetition rising while none falls shows the "
    "family open across that step, an active formation "
    "giving to the one and taking from the family and an active formation drawing on the other "
    "taking from it where only active formations give and take. "
    "Locality: each law holds of every world, its condition stated inside it at the steps and "
    "relata where the proof uses it, so that a premise selected for every step makes the "
    "condition hold at every step and the selection results are corollaries, no premise being "
    "derived; balance on a family across one step; with balance at a condition across a step, "
    "it comes to stand exactly when it stood at nothing and was given more than was taken from "
    "it, ceases to stand exactly when it stood and what was taken from it is all it had with all "
    "it was given, and, nothing being taken from a family balanced on, a member rises exactly "
    "when something taking part gives to it, which dissipation on the family excludes; an "
    "embodied relatum, embodied at both ends of the step and given to only by active formations, "
    "arises exactly when it comes to stand, so as an active giver other than itself gives to "
    "it; across a step at which a family without repetition holding whatever stands before or "
    "after it is balanced and dissipated on, with no closure, some standing changes exactly when "
    "the family's total falls, and with the family closed something taking part takes or gives "
    "exactly then; under a census of what stands, standing changes at arbitrarily late steps "
    "exactly when it changes at arbitrarily late steps across which what stands does not run "
    "down, by a bounded search with no decision, and so with the exchange; over any stretch what "
    "stands at its end with the steps at which the total fell number at most the total at its "
    "start with what it rose, which rises only across steps that do not run down, so that any "
    "count within the total standing has a change bound from a step after which every step runs "
    "down, wherever each counted change is a change of standing; a list covering what holds at "
    "one step, with nothing coming to be across a stretch after it, covers every step of the "
    "stretch, for any finite list what holds of it at the end with its ceasings is what held at "
    "the start exactly when none of it comes to be across the stretch, with a list holding "
    "exactly what holds at a step what holds at the end with what ceased number exactly those, "
    "and ceasing recurring needs coming to be recurring wherever some list covers what holds at "
    "arbitrarily late steps, and, with no decision, does not recur where a list covers what "
    "holds at one step and nothing comes to be after it. Openness's rest theorems, Counting's "
    "enclosure bound and binding of counting, Standing's bounds on what stands, the census law "
    "and the arising of an embodied relatum through another's giving are re-proved as its "
    "corollaries. "
    "Seeking: a target met at a state the law leaves unchanged is met at rest, and under a "
    "determined law seeking comes to rest with its target met exactly when it reaches such a state; "
    "a target of more than now is met only by change, and met at every step makes every "
    "configuration new, so no list holds them; a target of above all others is met at a state by "
    "at most one seeker, so no state left unchanged meets it for two; where what stands is listed "
    "at each step, a condition rising at arbitrarily late steps needs steps at arbitrarily late "
    "times across which what stands does not run down, and where what stands runs down at every "
    "step from some step on, its rises do not recur. "
    "Roles: a web or flow read with one kind of relatum, in which no formation is a condition, keeps "
    "support, dependence, renewal, consumption, the classes of formations, undermining, living "
    "events, arising, unceasing arising and a census, and what is taken and given, balance, "
    "that only active formations give and take, a present without repetition, takers, renewers, "
    "more without end and dissipation, and in it no active formation stands as a condition "
    "exactly while it is active or depends on itself; relabelling the conditions of a one-kind "
    "web onto themselves keeps dependence and undermining and changes which relata are embodied "
    "and which depend on themselves, so that identification is supplied by the shared index; "
    "where a relatum is so embodied and activity needs "
    "support, a formation depending on it at a positive need is active only while it is, activity "
    "passes along every chain of such dependence so that a relatum not active ends every formation "
    "whose chain reaches it, consuming it at a need of one ends it, a dependence on itself is met "
    "exactly while it is active, drawing on it across the step at which it ends breaks that "
    "dependence whatever ends it, even for a drawer that takes nothing and for its own last event, "
    "and in a balanced flow in which only active formations give it arises only as another active "
    "formation gives to it, a formation that need not be embodied, and that is embodied where "
    "only embodied relata give, as a source depending on nothing can be; a "
    "bee and a flower renew each other, a fox ends with the hare it draws on, and generations arise "
    "without end each given by the one before; an embodied relatum comes to stand as it arises, "
    "so it is given at least the standing it arises with, its arising replenishes every family "
    "containing it and embodied "
    "generation recurring in a family needs its replenishment to recur whatever is taken; "
    "whatever gives to a family dissipated on takes from it, so the arising of an embodied member "
    "of a family dissipated on lowers its stock and embodied members of a family dissipated on "
    "from some step on do not arise at arbitrarily late steps; under dissipation a finite family "
    "without repetition in which embodied members arise at arbitrarily late steps is open at "
    "arbitrarily late steps, and enclosed around from some step on it draws in, and with "
    "finitely many relata in all embodied arising does not recur; the arising of an embodied "
    "member of a family dissipated on comes with another member falling across the same step, "
    "while each generation of the brood arises in a closed family of it and the one before with "
    "nothing falling, so that family is not dissipated on; two sides handing one "
    "standing back and forth bear unceasing arising in a closed world without dissipation, "
    "burning a fresh fuel they bear it under dissipation while every finite family containing a "
    "side opens and the family of the sides draws in the fuel, with a sink exchanging with ever "
    "new relata instead dissipation holds vacuously and the sink opens the family of the sides "
    "while nothing flows into it, and a relatum whose activity is not its standing arises again "
    "and again with nothing given to it. "
    "Reserve: a reserve does not rise across a step at which its formation is unsupported and "
    "falls across each such step at which the formation is active; the zero reserve is exactly "
    "the premise that activity needs support, a condition in a balanced flow given nothing while "
    "its holder is unsupported and taken from, by whatever takes part, while the holder is active "
    "there is a reserve, as it is where the holder itself takes part and takes from it, while "
    "the supplied reserves of the dormant seeds are held by no condition of their webs, and an "
    "active formation whose dependences fail has a positive reserve, so where a held condition "
    "carries the formations, moving each unsupported dependence onto it at need one keeps "
    "levels, activity and drawing and meets the premise that activity needs support by "
    "construction; a formation unsupported from "
    "some step on is active only finitely often, over any stretch at most as often as its "
    "reserve at the start, and arises only finitely often, so after a loss without return, and "
    "after the end of an embodied relatum it depends on at a positive need, it is active beyond "
    "its support at most as often as its reserve; a reserve that also falls across every "
    "unsupported step at which it is positive bounds the time as well, the formation being "
    "inactive once as many steps have passed as its reserve, and along a chain of any length of "
    "relata each depending at a positive need on the one before it, those depended on embodied, "
    "the first having ended, each relatum is inactive once the reserves of the links before it, "
    "each read where the link before it ended, have passed, no chain going on without end where "
    "dependences climb a bounded rank, while without that decay, with excluded middle as a "
    "hypothesis, each relatum of such a chain is inactive from some step, no bound being "
    "given, and if every formation never supported, with a carried reserve and decided activity, "
    "had a step after which it is never active, the limited principle of omniscience would "
    "hold; a relatum standing as a condition "
    "while active, absent at some step and active later, came to stand across some step in "
    "between; a seed waking twice in the dark on "
    "its reserve, a seed waking once before its viability is spent, a fox outliving the hare "
    "by its fat, a chain in which each relatum outlives the one it depends on by one step and "
    "that chain cut to three relata attain these bounds, and the fox read with its dependence "
    "moved onto its fat meets the premise that activity needs support, its event at step one "
    "then not undermining, as it is under the published reading; a seed given its "
    "standing while dormant arises later with nothing given to it, and a relatum standing "
    "throughout wakes without end with nothing given to it, nothing taking part in its flow. "
    "Bounded dormancy needs its premises only over the stretch; a final ending stays, so a return later than the reserve finds none. "
    "Metaethics: on a connected whole with some living claim, significance of every living claim "
    "from every standpoint (living significance at claim level) is equivalent to a seed together with relational and "
    "standpoint neutrality; the positioned articulation D follows from the articulation premise A; a "
    "sound inquiry for new living content gives every position with access a contributory reason; "
    "living significance, C, D and the secured new content are stated in the core, which imports no ethics module. "
    "Each of seed, relational neutrality, standpoint neutrality, connection and A has a consistent "
    "countermodel, and each rival satisfies the same rule inside a formed boundary. The lifting rule L "
    "is transitive only through a live middle response. No premise is proved, no rejecting position is "
    "bound, and no duty, ranking, recognition or compliance is inferred. On a run read relationally, "
    "a condition in which every living formation participates discharges connection, and without one "
    "connection can fail; a consuming formation and one losing its support co-participate in the "
    "drawn condition, so under N_rel valuing the consumer's activity reaches the living events of the "
    "formation losing support. Read stepwise, an event is living when active and not undermining; the "
    "same discharge holds, an event drawing at a step that breaks a dependence is related to the "
    "broken formation, so under N_rel valuing it reaches that formation's living events, and both "
    "readings include the broken formation's own event. Read through relations, the stepwise reading "
    "of an event is the conjunction of the reading of its relations, and one event can have a living "
    "relation and an undermining one. "
    "Ranking: each course is a web, the law's unfolding read with fixed dependences; "
    "C over courses is stated through a frame whose realized claims are the events a "
    "reading includes; the course without a formation extends the course with it only if the reading "
    "withholds every event of that formation; under the whole-run reading, for every law of the "
    "support-gated family in which the focal formation draws beyond renewal, the course without it "
    "extends the course with it, so every comparison satisfying C ranks it higher; under the stepwise "
    "reading an event of the formation whose step leaves every need met is included, neither course "
    "extends the other, and an irreflexive, transitive comparison satisfying C prefers the course with "
    "the formation, malignant growth and winning by consumption being instances, while with no "
    "included event of the formation the stepwise reading too ranks its absence higher; under the "
    "stepwise "
    "reading sharing still extends winning by consumption; under either reading a course in which "
    "every need stays met extends a course of the family in which overdraw ends the sustaining "
    "formation's support, malignant growth being ranked below the same formation stopping before "
    "the threshold, while with a third formation sharing the condition neither course extends the "
    "other under the stepwise reading. Under easing (activity needing support in one course and "
    "following it in the other, which asks no more, holds every condition as high and draws on "
    "nothing more) an event the stepwise reading includes in the first stays included exactly where "
    "the second does not undermine there, so the second extends the first under the stepwise "
    "reading exactly when it undermines no event the first includes and includes one the first "
    "withholds; a course whose levels never fall undermines nothing; in ThirdParty the restrained "
    "course undermines the focal event at step 3, which the overdrawing course includes. The "
    "relation-level reading (a formation's relation to a condition at a step, the living of "
    "Web.relations) withdraws under easing exactly the relations the easing course no longer takes "
    "part in or undermines, its law is the whole-run one where no level falls and every relation is "
    "kept, and in the two-part family it leaves absence and occurrence unranked as the stepwise "
    "reading does. Read in two tiers, the sustaining formation's included events basic and the focal "
    "formation's gains, the course without the focal formation is lexically above the course with it "
    "under the stepwise and relation-level readings, so every comparison meeting J1 "
    "(Lexical.BasicPriority) ranks absence above malignant growth. "
    "Correspondence: under the discipline that two events are related through a condition only "
    "when one draws on it and the other depends on it at a positive level, a condition nothing draws "
    "on or no dependence on which can fail relates nothing and undermines nothing, and adjoining one "
    "leaves living, the relation and connection unchanged, while under co-participation adjoining a "
    "condition every formation requires at level zero connects every web; every undermining relation "
    "is an interaction, though interaction orders no steps and does not ask whether the drawing "
    "changes the level, and under N_rel valuing any drawing event reaches every living dependent "
    "at a positive level; a condition on which every living event bears, with a living drawer and a "
    "living dependent, connects the whole; in one example two dependents are connected through a "
    "living use of their condition and not when its only use undermines them, while co-participation "
    "connects them in both; adjoining a renewed condition every formation depends on at a positive "
    "level, drawn on by one living event, still connects every web without changing living; read "
    "with one kind of relatum a web keeps the connection of co-participation and of interaction, "
    "drawing on a relatum that depends on itself interacts with each of its active events, so a bee "
    "and a flower each depending on itself and on the other are connected with no third condition "
    "and living significance there is exactly a seed with both neutralities, while where each depends only on the "
    "other neither co-participation nor interaction relates the bee to the flower, though both "
    "are embodied; relabelling the conditions of a one-kind web onto themselves keeps the "
    "connection of both valuations. "
    "Capture: carriers of a target each leaving at least as many offspring as each other parent, "
    "their offspring stand to the others' at least as the carriers stand to the others, and "
    "strictly where each carrier leaves more and both are present; where what stands is listed, "
    "descent at arbitrarily late steps needs steps at arbitrarily late times across which what "
    "stands does not run down, and where it runs down from some step on descent does not recur; "
    "where the next configuration depends on the rule and not the state, perturbing the state alone "
    "is re-absorbed from the next step on, the instance of Mechanism's re-absorption with the rule as "
    "the projection. "
    "Evolution: a relatum descends from a formation across a step when the formation takes part "
    "in the step and gives to it and the relatum comes to stand across it; over any finite family "
    "of parents, each with finitely many offspring, and any amounts read of them, the offspring's "
    "total with what transmission lowered equals the parents' amounts, each counted once for every "
    "offspring, with what transmission raised, the counting form of Price's equation, an "
    "arithmetic identity with no premise whose weighted total is not selection proper: with "
    "every parent having k offspring it is k times the parents' total; "
    "where only active formations give and activity needs support, a formation a relatum descends "
    "from across a step is supported there, so one unsupported at a step leaves no descendant "
    "across it and one never supported leaves none, and read of needs on a condition every parent "
    "depends on, the parents' needs weighted by their offspring are at most the level counted "
    "once for every offspring; where "
    "a flow transmits a dependence within a bound, a descendant depending on the condition at its "
    "first standing step descending only from formations depending on it and needing it at most "
    "the bound more, a descendant's need is at most the condition's level at the giving step plus "
    "the bound, met there only when the bound is zero, as a child transmitted within one and "
    "never supported shows, and in a balanced flow its need with everything taken from the "
    "condition since an "
    "earlier step is at most the level then with everything given since, plus the bound; a parent "
    "taking from a pool and giving to two descendants leaves the one inheriting its need "
    "unsupported from its first standing step on, while the one needing less is supported, active "
    "and takes in turn, and without the premise that activity needs support a formation active "
    "beyond its support transmits a need above the level at its giving step. "
    "Along a lineage need drifts at most δ a generation. "
    "A goal descends exactly where it passes across each descent from a carrier. "
    "SelectionTerm: over any finite family read with weights and amounts, the number of members "
    "times the weighted total with the discordant pairs is the total weight times the total amount "
    "with the concordant pairs, so with offspring numbers as weights the weighted total exceeds its "
    "uniform share exactly where concordance exceeds discordance, uniform offspring numbers or "
    "amounts leaving neither, and with Price's counting identity the number of parents times the "
    "offspring's total with what transmission lowered and the discordant pairs is the number of "
    "offspring times the parents' total with the concordant pairs and what transmission raised; "
    "where only active formations give and activity needs support a reading highest at the "
    "supported parents has no discordant pair, and over generations of descent its mean, never "
    "lowered by transmission, does not fall over any stretch and with exact transmission moves only "
    "upward, through a step with concordant pairs; over generations each the offspring "
    "of the last, "
    "the mean amount is kept across a step exactly where these balance and rises exactly where "
    "they raise, is kept or rises over a stretch where it is at every step, and a moved mean has an "
    "unbalanced step, found by deciding each, with selection proper where transmission is exact and "
    "inexact transmission where offspring numbers are uniform. "
    "Reproduction: read on the weights themselves no pair is discordant, so the number of members "
    "times the total of the squared weights is the square of the total weight with the squared "
    "differences over pairs, equal to the square exactly where the weights are uniform; over "
    "generations read by offspring number a generation's total is the next size, the mean offspring "
    "number does not fall where transmission lowers none and with exact transmission rises exactly "
    "where offspring numbers vary; a parent's offspring number is at most what it gives them and, "
    "its offspring distinct within a family dissipated on, with one more at most what it takes from "
    "the family; distinct offspring standing within a family balanced and dissipated on number, with "
    "the formations taking from it, at most its stock; a lineage within a family balanced and "
    "dissipated on at each step reproduces at most its stock many steps and ends, and read by "
    "offspring number one that began reproducing has a step at which transmission lowered offspring "
    "number by more than the concordance and what transmission raised; without dissipation a "
    "lossless relay keeps a lineage going within a family of stock one; counted Cauchy-Schwarz over "
    "any finite list, so the concordance with the discordance of offspring number with any carried "
    "amount, squared, is at most the squared differences of offspring numbers over pairs times those "
    "of the amount, attained on offspring number itself, and with exact transmission the "
    "cross-multiplied rise or fall of the amount's mean, squared, is at most that; with carriers "
    "leaving k carrying offspring and m not and others w, the carriers' share rises exactly where "
    "d k exceeds c m + d w, never where k <= w, is kept at s / (s + m) where k = w + s, stays on its "
    "side of that balance, and read as generations the step is balanced exactly there with "
    "transmission lowering c m; witnesses an amount with no covariance beside varying offspring "
    "numbers, and carriers at the threshold and at the balance; the breeding value, an amount "
    "combining carried amounts whose covariation with each is d times offspring number's, has d "
    "times its covariation with offspring number equal to its own spread, at most d^2 times offspring "
    "number's, and with exact transmission d times the cross-multiplied rise of its mean is that "
    "spread; witnesses an additive and an interacting offspring number. "
    "SelectionPace: across a step at which the flow balances on the family a lineage occupies, "
    "offspring each coming to stand at m or more number, m for each, at most what stood and what "
    "flowed in; with exact transmission and each parent standing at no more than m, m times the next "
    "total of an amount is at most m times this one with what flows into each carrying lineage, "
    "counted lineage by lineage, the mean of a population not shrinking rises within it, and a rise "
    "nothing feeds shrinks the population; for an amount of zero or one the carriers' rise is within "
    "what the rest of a whole falls by and what flows into the whole, and within the inflow into "
    "their joint lineage; with what flows into each parent's lineage, with m, at most k m, a parent "
    "leaves at most k offspring and the total grows by at most k^T over T steps; read by offspring "
    "number, m times the squared differences of offspring numbers over pairs is at most the size "
    "times the next generation's inflow, and with offspring number inherited the response of any "
    "amount, squared, is bounded by the next step's inflow; with the inflow into the whole or into "
    "the population's own lineage in place of the carried inflow the response law fails. "
    "SelectionLevels: over a family listed as k groups of equal size, the whole's concordance with k "
    "times the groups' own discordance and the discordance among groups read by their totals equals "
    "the whole's discordance with k times the groups' own concordance and the concordance among "
    "groups (the multilevel form of Price's equation, the law of total covariance with denominators "
    "cleared); an amount selected against within the groups is selected for in the whole only where "
    "selection among the groups goes for it, and conversely; uniform groups leave selection among them "
    "alone, groups alike in total k times selection within; over listed generations with exact "
    "transmission the mean rises exactly where the two levels together select for the amount; "
    "lineages of groups uniform in an amount keep the value each was founded at under exact "
    "transmission, so nothing is selected within them and the mean rises exactly where the "
    "lineages' means select for the amount; where each member's offspring number with k per unit "
    "of its own amount is a base with b per unit of a reading, the selection term is b times the "
    "reading's covariation with the amount less k times its spread; with returns to groupmates in "
    "groups of m, selection within goes against keeping by b + c times the groups' spreads, among "
    "groups for it exactly where b + c falls short of m b, and the whole selects for it exactly where "
    "b + c times the spread falls short of m b times the spread among groups; where each unit kept "
    "costs its keeper K, brings s back to it alone and gives q to every member of its group, the whole "
    "selects for keeping exactly where K times the spread falls short of s times it with m q times the "
    "spread among groups, the rule of returns to groupmates its case with nothing kept; witnesses where the "
    "whole goes either way, by the counts and by how the groups are founded. "
    "SelectionShift: a common shift of offspring numbers leaves the selection term proper unchanged and "
    "enlarges the next generation by the shift for each member; a positive term makes the next generation "
    "nonempty and both terms are zero where it is empty; a term positive at unboundedly many steps keeps "
    "every generation nonempty, as does a positive term with exact transmission of offspring number from "
    "its step on, and exactness at one step alone does not; within any horizon, the terms through it of a "
    "course nonempty there are shared by a course that goes on and one that ends, and, from a nonempty "
    "first cohort, terms zero after some step by a course nonempty at every cohort and one that ends. "
    "LineageRegions: descent within a kind read as a lineage continuation on the map, at the grain of "
    "activity and of support; where only active formations give, an embodied offspring born within the "
    "kind is a carrying renewal, a revival counting as a birth; where listed offspring continue their "
    "parents, a whole cohort degenerating makes a later cohort empty, exactly so where the census holds "
    "every continuation, so, from a nonempty cohort, a term positive at every nonempty cohort from it on "
    "leaves not every member of that cohort degenerating, while at a kind grain separating offspring from "
    "parents the term is positive and every member degenerates; for every horizon, the same terms through "
    "it with a marked line generating in one course and the lineage degenerating in the other. "
    "LineageRegimes: gating with excess, dissipation within the family and a draw on a condition given "
    "nothing, each read as a decider of a lineage's region under a premise on the line's reach, are "
    "regimes whose horizon the stock sets, and takers at least doubling, each drawing a unit, each active "
    "one taking from the condition and no cohort listing a member twice, stop within the logarithm of the "
    "level; from every positive stock a relay generates and a run-down degenerates, so the stock decides "
    "neither fate; under renewal from outside no gated premise holds. "
    "LineageDrawdown: restatements of landed lemmas; under balance a family's stock is below a need after n steps exactly where its "
    "stock before with everything given is below the need with everything taken; where activity needs support a "
    "line ends on every branch where everything it reaches at one step requires a member of a family below its "
    "need there, and on the census generations of descent end there with the selection term, near-definitional; "
    "in a witness a line drawn past a renewal given from no condition, from too small a stock, degenerates, the "
    "coupled gate failing. "
    "GroupEnding: where every group with less of an amount than another leaves no offspring nothing "
    "is discordant among the groups, so the whole selects for the amount exactly where k times the "
    "within-group discordance is below k times the within-group concordance with the concordance "
    "among groups, and with groups uniform in it never against it; where only active formations "
    "give, a formation not active leaves no descendant, and a member depending on a condition whose "
    "gated renewal ran into joint excess leaves none from then on; over generations of descent with "
    "exact transmission the mean rises where the groups with less are not active and a group with "
    "more leaves offspring; one condition shared by every group, once it ends them, leaves the next "
    "generation empty; a member depending on any condition of a family whose renewal is gated on the "
    "family read as one leaves no descendant after the family's excess, groups whose members depend "
    "on one such family end together with nothing selected among them, and where the groups with less "
    "of an amount depend on such a family they leave nothing; with groups formed by descent from "
    "groups uniform in an amount and exact transmission, where at each step the lineages founded "
    "lower are not active nothing is discordant and the mean never falls below where it started, "
    "rising wherever a higher lineage leaves offspring beside a lower one. "
    "SelectionHorizon: on counts a strict rule held moves the ratio geometrically; read with the share the others' share "
    "stays below every bound from some step on, read against it both kinds keep a share exactly when the reading gaps are "
    "bounded; on the World the drawers' selected rise ends their condition by a computed bound, the whole then selecting "
    "against drawing where the holders' condition is their own, every group ending where it is shared. "
    "WhatLasts: if each member of a finite list closed under feeding consumes a required, balanced condition for more steps than its starting stock, "
    "each is fed from an internal loop with at least two distinct members when none gives back to its consumed condition during its stretch, and on a balanced flow where only active formations give and activity needs support, after a certified drain "
    "starts, the ending stock plus the length of any stretch of positive uptake is at most the stock at the start of the stretch. "
    "RootForms: rows stated on the grammar under named hypotheses, each needed by a countermodel over one point "
    "with its fit; where giving lies within giving from a region and listed descent within giving, a listing wholly "
    "outside the region has no listed offspring, and GroupEnding's all_end is that form at one step, each hypothesis "
    "met by definitions alone, certified by rfl; where what comes to stand is given to, dependence is inherited "
    "along descent and nothing descended from depends before a step, nothing coming to stand depends after it: the "
    "relational part of Flow's no_new_dependence, whose balance meets the first hypothesis only through amount "
    "reasoning. "
    "Founding: where a family of conditions ran into excess under the coupled gate every member of a "
    "later generation of descent is the offspring of a member not depending on the family, and a "
    "lineage confined to the family has no member after its end, whatever selection within had "
    "raised it to; in generations founded uniform, selection within at a step needs transmission that "
    "raised or lowered the amount before it; over wholes each founded by one part, transmission across "
    "a generation of wholes is how far the next founders moved within the whole, and where the "
    "next founders carry their founder's value the mean founding value rises exactly where selection among "
    "wholes goes for it. "
    "Drift: a next generation of two kinds sampled n times from listed offspring, p of the first "
    "kind and q of the second, each sampling weighed by the ways of drawing it; p + q times the "
    "weighted count of the first kind is n p times the whole weight (p + q)^n, and likewise for the "
    "second; where (p + q) h + g = N p the samplings with at most h/N of the first kind weigh, times "
    "n^2 g^2, at most N^2 n p q (p + q)^n, and at least q^n, the weight of the samplings with no draw of "
    "the first kind; over listed generations a step that raises the mean of an amount held or not "
    "has a positive gap with that bound, and on the base so does a step at which the groups with less "
    "of the amount are not active; over k sampled generations of a population of N, each drawn from "
    "the last, the final count summed over the histories is h (N^N)^k, the counts 0 and N absorb, the "
    "histories still varied weigh at most r^k with r + 2 = N^N, and N times the histories fixing the "
    "first kind lies within N r^k below h (N^N)^k and at most it; with selection in the draw, "
    "replacement one at a time up with weight a and down with b among M + 1, the potential with steps "
    "b^j a^(M - j) keeps its weighted value over any number of steps, the histories fixing the first "
    "kind times the potential at the top lie within the potential at the top times r^m below "
    "(a + b)^((M + 1) m) times the potential at the start, with r + a^(M + 1) = (a + b)^(M + 1), the "
    "share at least the starting share where b <= a, above it where b < a and equal where a = b, and "
    "the favoured kind lost with weight at least b^i, these the case at constant weights of replacement "
    "with weights read from the count, up u i, down d i and a step leaving the count e i, every step "
    "weighing T together: there the potential with steps the downward weights at 1 to j times the upward "
    "at j + 1 to M keeps its weighted value, the same fixation bounds hold, losing the first kind is "
    "never ruled out, and where the counts above s favour the first kind the histories losing it from "
    "s + n, t to the top, weigh times the upward weights across the stretch at most t times the downward "
    "weights there times the whole, and below the balance likewise for fixing it; witnesses one draw "
    "from three and two, two members over one generation, and two members fixing the favoured kind two "
    "of three. "
    "Space, one structure for Ren's proposal (an AI reading): a world is relata read with one "
    "kind, the flow among them and their web, and the space is every world; the laws stated with "
    "no premise hold of each; in a finite world whose activity is decided, arising recurs exactly "
    "when ceasing does, asked of every finite world without decidability this law is "
    "equivalent to excluded middle, and with excluded middle as a hypothesis it holds of every "
    "finite world, "
    "while with infinitely many relata either recurs without the other; the activity reading "
    "is named arising and ceasing, English names Ren confirmed, and which parts Ren's generative and "
    "degenerative name is Ren's to choose; activity needing support, balance, "
    "only active "
    "formations giving, only active formations taking what they draw on, dissipation, embodiment "
    "and a reserve carrying activity are each met by some worlds and not by others; among finite "
    "worlds arising recurring or not, and with decided activity ceasing recurring or not, occurs "
    "both with every event living and with some event not living, a grazer drawing down a pool "
    "another relatum depends on giving the latter without drawing on a self-bearing relatum at "
    "its own ending, while the relatum depending ends at that step, as under activity needing "
    "support undermining a dependence persisting unchanged leaves the relatum depending "
    "inactive after the step, its ending where it was active, while in a finite, balanced "
    "seed bank with every relatum embodied and activity needing support a drawer undermines a "
    "dormant seed's dependence and nothing ever ceases; in a finite, balanced, dissipative world in "
    "which whatever arises is embodied, neither arising nor ceasing recurs, with no decision "
    "procedure, and without finiteness, dissipation, balance or embodiment arising can recur, the "
    "world failing balance exchanging at every step. "
    "Premises: a census and bounded transmission are premises of worlds too; activity needing "
    "support makes activity carried, embodiment makes whatever arises embodied, a finite world "
    "whose activity is decided has a census, and where only active relata take and the flow "
    "dissipates only active relata give across an enclosed step, and every step of a finite "
    "world is enclosed; activity needing support, balance, only active relata giving, only active relata "
    "taking what they draw on, dissipation, embodiment, a census and bounded transmission are "
    "independent, each failed by a world meeting the other seven, the worlds failing a census or "
    "only active relata giving being infinite, and for balance a draining world takes from a "
    "closed family at every step; mutualists active throughout meet all eight, and a finite "
    "world which meets them comes to rest, with no decision procedure, by balance, "
    "dissipation and embodiment; in hatch, not finite, all eight hold and each binds, "
    "something meeting the condition of each, though its ground relata are idle and only the "
    "food, the parent and the young are ever active, so that a census follows from the list "
    "of what is ever active; binding is an instance of each condition, which need not exclude "
    "anything the representation allows; no finite world binds every premise, and without its "
    "idle ground hatch is a finite world meeting the eight in which every condition but the "
    "census has an instance. "
    "Sampling: read at strictly increasing times, balance on a family composes across a coarse "
    "step where each relatum is listed once at the fine steps inside, dissipation composes with "
    "no condition, closure across a coarse step is exactly closure across each fine step inside, "
    "and running down composes where the family holds what stands at the two coarse ends, so the "
    "law of one exchange and the exact conditions of coming to stand and ceasing to stand hold "
    "across the coarse step; balance and dissipation do not compose back to the fine steps, and "
    "only active relata giving, only active relata taking and bounded transmission are "
    "step-relative. "
    "Tower: continuous time as a tower of ever finer discrete readings, each level read at strictly "
    "increasing times from the next; the laws pass to coarser levels, and the changes across a "
    "coarsest stretch read at any level, what stands running down at each fine step, number at most "
    "the total standing at its start, independently of the level. "
    "Openness: under balance and dissipation, across a step enclosed around what stands, the "
    "total standing does not rise and any condition's standing rising or falling lowers it, so "
    "where what stands is listed and every step from some step on is enclosed around it, "
    "standing stops changing, and so does the exchange, any taking or giving at such a step "
    "lowering the total standing, while without enclosure, dissipation, balance or the census "
    "of what stands the exchange recurs in exposed, the cycle, leaking and throughput; in a world with a census whose activity is decided, ceasing "
    "recurs only where arising recurs, not conversely; where at most B relata are active at "
    "each step arising recurs exactly when ceasing does, every census of a finite world is "
    "bounded by the number of its relata with no decidability, a procession with one relatum active at a time among infinitely many keeps "
    "arising and ceasing, and accretion has no bound; a bound returning within some number at "
    "arbitrarily late steps keeps the two together, while in slow, for any non-decreasing, "
    "unbounded bound however slow, the relata below it are active, arising recurs and nothing "
    "ceases; under a census of what stands, ceasing to "
    "stand recurring needs coming to stand recurring, and with a bound they recur together; "
    "where what stands is listed, whatever arises embodied, balanced and dissipative, enclosed "
    "around what stands from some step on, arising stops and settles; the rest theorem: with "
    "a census of what is active as well, the world comes to rest with no decision procedure, "
    "the census used only as a list covering what is active, under which ceasing recurring "
    "leaves a later arising unrefuted after every step, which settling refutes, finite worlds "
    "being a case, the census "
    "of what is active needed (attrition) and the census of what stands needed (throughput, embodiedThroughput), "
    "and in every world to which it applies not unboundedly many relata ever stand or act, "
    "while a list holding every member that ever holds, for every listed determination whose "
    "coming to hold does not recur, would give the limited principle of omniscience; "
    "a world with a census whose relata are embodied, balanced and dissipative, enclosed from "
    "some step on, comes to rest without being finite and without deciding equality, so its "
    "arising without end is incompatible with every late step being enclosed; the sides of "
    "Shuttle exchanging at zero net with an unbounded ground meet all eight premises, no step "
    "enclosed, total standing one, and keep arising without end, while a side holding its "
    "standing in exchange at zero net with an unbounded ground meets all eight with no step "
    "enclosed and never arises or ceases, and mutualists meet the "
    "eight with every step enclosed and come to rest, as does hatch, with every premise "
    "binding, after one arising and one ceasing. "
    "Decidedness: a proposition is decided where it holds or fails, which a decision procedure "
    "gives as data; a number counts the members of a list of which a determination holds where "
    "it sums their indicators, a count exists exactly where each member counted is decided, is "
    "unique, and where a procedure decides is its marks; over a stretch, wherever the counts "
    "exist, those holding at the end with those that ceased are those holding at the start with "
    "those that came to be, with no decidedness even inside the stretch, and likewise where what "
    "holds is listed at each step; in a finite family, while nothing ceases each member comes to "
    "be at most once, so where coming to be recurs ceasing never stops for good, and conversely, "
    "with no decidedness, the step being found where the stretch is decided; decided from some "
    "step on, coming to be recurs exactly when ceasing does, in finite families, in webs with "
    "finitely many formations and in finite worlds, a covering list asking decidedness only of "
    "its members; an amount that does not rise settles, so the rest theorems need no decision "
    "procedure. "
    "A conclusion following from a proposition and from its failure holds wherever it is stable, with the proposition undecided. "
    "Refinement: members of a list pairwise apart under a relation joining each member to itself "
    "are no more than the list; a chain of equivalences, each finer than the one before and decided "
    "among N listed members, with c of them apart at the first step, stops refining at some k with "
    "k + c <= N, and the decisions of finitely many propositions are together refuted by nothing. "
    "PredicateIteration: for a step on predicates that preserves inclusion and whose value at the start "
    "lies inside the start, where a list holds every state of the start, the iterate at the list's length "
    "lies inside the next, holds exactly what is in every iterate, and is the largest class inside the start "
    "that lies inside its own step; for a step that preserves inclusion and whose start lies inside its own "
    "first step, with G the proposition that a state y is in the iterate at a list's length: if the step "
    "commutes with implication to G and the list holds every state at which membership in the start "
    "implies G, then y in any iterate is in the iterate at the list's length. "
    "RisingIteration: where a list holds every state, every monotone step commutes with implication to "
    "falsity, so for a monotone step whose start lies inside its own first step a state in the iterate one "
    "past the list's length cannot be refuted to be in the iterate at its length, and is in it where that "
    "follows from its double negation; if for every monotone step on a one-state type being in iterate 2 "
    "from the empty predicate implied being in iterate 1, every proposition would be decided. "
    "Counting: what the premises add to the laws of counting, the tally being the whole law "
    "of counting with no premise: "
    "relata queuing with nothing flowing meet every premise but "
    "embodiment and relata queuing that stand while active every premise but balance, so a "
    "property of a census's counts holds in every world meeting either seven exactly when it "
    "holds of every tally, while balance and embodiment, with only active relata giving, "
    "leave nothing arising across a step at which nothing is active, which no tally law "
    "requires, and that is all the eight add: an open queue, its front giving to each "
    "relatum joining, taking from each leaving and while active exchanging a unit each way "
    "with every ground relatum, meets all eight wherever nothing joins an empty queue, so a "
    "property of the counts holds in every world meeting the eight exactly when it holds of "
    "every tally in which nothing arises across a step at which nothing is active; in the "
    "open queue dissipation, activity needing support and bounded transmission hold vacuously, "
    "and where every premise binds every census counts something arising, which is no law "
    "under the eight. "
    "Under each of the 256 selections of the eight premises the laws of counting are the "
    "tally alone, or the tally with nothing arising across a step at which nothing is "
    "active, the second exactly where balance and embodiment are selected with only active "
    "relata giving, or with only active relata taking and dissipation: at a step at which "
    "nothing is active nothing is then taken, whatever is given comes to stand and is active "
    "after the step, the relata active after it form a closed family, and dissipation lets "
    "nothing be given to it; a queue driven by an inactive ground relatum meets every premise "
    "but only active relata giving and taking, and the open queue, whatever its counts, "
    "every premise but only active relata giving and dissipation. "
    "Under balance and dissipation, with every "
    "step from some step on enclosed, the relata active together with the steps of change "
    "since stay within the total standing at that step, and an enclosed queue, its front "
    "standing at what the bound leaves and taking from each member what its standing "
    "loses, is enclosed by its span and meets all eight premises under every tally with a change "
    "bound from the first step in which nothing joins an empty queue, so a property of the counts "
    "holds in every world meeting the eight and enclosed from some step on exactly when it "
    "holds of every tally with a change bound from the first step in which nothing arises across a step "
    "at which nothing is active; on finitely many places such a queue is a finite world "
    "meeting the eight, so finite worlds have the same laws of counting; with one member "
    "replaced across the first step dissipation binds and the bound is attained, and a step "
    "after which nothing arises, for every finite world meeting the eight whose activity is "
    "decided, would give the limited principle of omniscience. "
    "Under each selection of the premises, with every step from some step on enclosed, "
    "balance, dissipation and embodiment leave nothing arising across an enclosed step at "
    "which nothing is active, and where the three are selected the laws of counting add a "
    "change bound from some step with nothing arising from then on across a step at which "
    "nothing is active; an enclosed queue closing at that step, every relatum exchanging a "
    "unit each way with the front before it, witnesses this where neither only active "
    "relata giving nor taking is selected; the change bound is a law under enclosure exactly "
    "where balance, embodiment and dissipation are selected, and otherwise enclosure adds no "
    "law. "
    "In finite worlds every step is enclosed, so under each selection the laws of counting are "
    "those of a tally with at most some number active at each step, adding nothing arising "
    "across a step at which nothing is active exactly where balance and embodiment are selected "
    "with only active relata giving or with dissipation, and a change bound from the first step "
    "exactly where balance, embodiment and dissipation are selected; a queue seated in turn round "
    "a ring of places counts every such tally, with nothing standing meeting every premise but "
    "embodiment, with each place standing while held every premise but balance, and with the "
    "front's place taking what falls and giving what rises every premise but dissipation; finite "
    "worlds and worlds enclosed from some step on have the same laws of counting under a "
    "selection exactly when it bounds change and binds counting. "
    "Where every premise binds, each condition having an instance, the laws of counting under "
    "the eight are the tally, that nothing arises across a step at which nothing is active, and "
    "that something arises: a queue closed once, open across every step but one, at which its "
    "front stands more than join, exchanges only within the queue and loses that excess, every "
    "relatum depending on every relatum at what it stands at, meets the eight with every "
    "premise binding wherever something joins across some step, though there activity needing "
    "support and bounded transmission hold whatever is active and whatever flows; every premise "
    "binding decides neither rest nor change without end, and no finite world binds every "
    "premise, while in finite worlds in which every premise but the census binds the laws of "
    "counting under the eight are those of finite worlds and that something arises. "
    "Under each selection, where each selected premise binds, the laws of counting are those "
    "under the selection and three more: something is active, exactly where activity needing "
    "support, only active relata giving, only active relata taking or embodiment is selected; "
    "something arises, exactly where embodiment is; and something arises across a step at "
    "which something is active, exactly where embodiment is selected with balance and only "
    "active relata giving or only active relata taking and dissipation, or with only active "
    "relata giving and bounded transmission; saturating a web, every relatum depending on "
    "every relatum at what it stands at, keeps the premises a world meets where levels are "
    "bounded, and a lossy queue, its front exchanging a unit each way with itself and each "
    "member joining and losing one unit more, and a relay handing one of two units to a "
    "ground relatum and losing the other, witness the rest. "
    "With every step from some step on enclosed, where every premise binds the laws of "
    "counting under the eight are those under enclosure and that something arises, an "
    "enclosed queue with its web saturated binding every premise. No finite world binds a "
    "selection with the census; in finite worlds, under each selection without it, where each "
    "selected premise binds, the laws of counting are those of finite worlds under the "
    "selection and the same three, the third also where embodiment is selected with balance "
    "and dissipation, or with only active relata taking, dissipation and bounded transmission, "
    "which in a finite world give only active relata giving; a relay beside a ring, a lossy "
    "ring and a ring exchanging a unit each way with its front's place witness them. "
    "With every step from some step on enclosed, where the premises of each selection bind, "
    "the laws of counting are those under enclosure and the same three, each under the same "
    "selections as where nothing is enclosed, since what arises may arise before enclosure; "
    "the relay and the lossy queue, a queue exchanging a unit each way with its front, and a "
    "queue closing at a step at which something is active, whose front sheds a spare unit "
    "there so that dissipation binds at a closed step, witness them. "
    "Standing: where every relatum is embodied what stands is what is active, and where "
    "embodiment is not selected a queue whose members stand without acting, fed by a ground "
    "relatum active throughout and standing at nothing that exchanges a unit each way with "
    "every ground relatum, meets every other premise whatever its counts, so under each "
    "selection the laws of counting what stands are those of counting what is active; under "
    "balance and dissipation alone, with every step from some step on enclosed, the change of "
    "any census of what stands stays within the total standing at that step and nothing comes "
    "to stand across an enclosed step at which nothing stands, so with enclosure from some "
    "step on the laws of counting what stands add, where balance and dissipation are selected, "
    "a change bound from some step with nothing coming to stand from then on across a step at "
    "which nothing stands, a waiting queue, whose next to join is active before it stands, "
    "witnessing this without embodiment; in finite worlds the laws of counting what stands are "
    "those of a tally with at most some number standing at each step, nothing coming to stand "
    "across a step at which nothing stands where the selection binds counting or selects "
    "balance and dissipation, and a change bound from the first step where it selects balance "
    "and dissipation, a ring each of whose places is active throughout witnessing the rest. "
    "The premises add nothing to the law of counting dependences: members of a queue, or "
    "places of a ring, depending while in it on a common condition standing at one and "
    "active throughout, each needing a unit of it and met, with nothing flowing, meet all "
    "eight whatever the counts, so under each "
    "selection, with enclosure from some step on and in finite worlds, where at most some "
    "number hold at each step, the laws of counting dependences are the tally's. "
    "Descent: read with one kind of relatum, an event living on a relatum, drawing on it and "
    "depending on it at a positive need, is related to that relatum's events, and an event is "
    "related to the events of the relata it descends from and that descend from it, descent "
    "relating every event of the two, while a give entry "
    "of a formation taking no part makes no descent; living on, like interaction, needs a "
    "dependence that can fail, so under the premise that activity needs support the relatum an "
    "active formation lives on stands at that step and, if embodied, is active there, while a "
    "dormant relatum standing while asleep can be lived on; under N_rel valuing an "
    "event that lives on a relatum reaches that relatum's living events and conversely, and "
    "valuing any event of a formation reaches the living events of the relata descending from "
    "it and conversely; in a balanced flow in which only active formations give, an embodied "
    "relatum that arises descends from another formation active at that step; generations "
    "each given by the one before are connected by descent and by neither co-participation "
    "nor interaction, and living significance there is exactly a seed with N_rel and N_std; a bee and a flower "
    "depending only on each other are connected by living on, and relabelling their "
    "conditions each onto the other keeps co-participation and interaction and removes that "
    "connection; a seed descends from the parent that provisioned it while dormant, and "
    "waking from dormancy descends from nothing. "
    "Resolution: counted in a unit that may split into finer units across each step, the "
    "splitting counted as one more formation, which gives each condition the finer units it "
    "adds and takes nothing, makes balance at that resolution the spine's balance; with it "
    "counted a flow dissipates on a family exactly where its own formations do and the "
    "refinement gives the family nothing, so across a step enclosed and dissipated on with it"
    " counted the refinement gives nothing, and in a world with a census and embodied relata,"
    " balanced at that resolution and, with the refinement counted, dissipative and enclosed "
    "at every step from some step on, neither arising nor ceasing recurs, with no premise "
    "added to the spine's; without counting it the same holds wherever the refinement gives "
    "nothing, where taking from a closed family and the activity of a formation beyond "
    "support also stop, and each witness below is fed by it; a flow balanced at a refining "
    "resolution and dissipative has, over any family closed from some step, the quanta of the"
    " unit of that step it loses within the loss law: where each step loses k quanta, the "
    "quanta counted from that step are at most q times the quantity there, so steps losing at"
    " least 1/q of the unit number at most q times the stock and do not recur; with the unit "
    "fixed, taking from a closed family stops; where every closed family gets back at most q "
    "parts in q + 1 of what is taken from it, everything taken from a family closed from some"
    " step, summed with each step's amount counted in the unit of that step, is at most q + 1"
    " times its stock there and everything given back at most q times, in a world with a "
    "census, embodied relata and every step enclosed likewise of what stands, the bound being"
    " the least, approached by a pool passed in full at each step with q parts in q + 1 given"
    " back; each count of a size follows from it, so formations taking at least 1/p of the "
    "unit from a family closed from some step number at most p (q + 1) times its stock, and "
    "in a world with a census, embodied relata and every step from some step on enclosed, "
    "relata gaining at least 1/p of the unit number at most p q times the total standing, so "
    "such gains, and arising at that size, do not recur; relata falling by at least 1/p of "
    "the unit number at most p (q + 1) times the total standing, so neither arising nor "
    "ceasing at that size recurs; where each active step beyond support lowers the reserve by"
    " at least 1/p of the unit, an unsupported formation is active at most p times its "
    "reserve, the spine's reserve being the case of p one at a fixed unit; at a unit "
    "splitting without end, a closed pool is taken from without end, the flow not balanced at"
    " the fixed unit, a whole unit is exchanged at every step with one unit of the step after"
    " lost and no proportion lost, a new relatum arises at every step inside an enclosure "
    "with half of what is taken lost, the world not balanced at the fixed unit, two sides "
    "hand a whole unit back and forth inside an enclosure, each arising in turn, with no "
    "proportion lost, and a formation never supported is active at every step, its reserve "
    "falling in the finer unit at each with no least fall; where the flow dissipates and each"
    " formation taking at least 1/p of the unit loses at least 1/m of it, such takings number"
    " at most m times the stock, while a whole unit passing in ever more, ever smaller "
    "transfers, each size with a least loss, arises without end and is taken without bound in"
    " amount. "
    "Amounts: over amounts with an associative, commutative addition with nothing as its unit "
    "and an order that addition keeps and cancels, with nothing least and possibly dense, the "
    "losses of a stock that falls by them, added since a step, are within its value there; an "
    "amount that does not rise from a step on and falls by at least a least loss at each step at "
    "which a change happens, with its value there not within m copies of the least loss, does not "
    "change at arbitrarily late steps, and with the premises read as far as can be refuted it is "
    "not the case that after every step a later change stays unrefuted; in Archimedean amounts "
    "a least loss above nothing suffices; with no least loss, in Archimedean amounts, for every "
    "amount above nothing fewer than some count of steps lose at least it, and steps losing at "
    "least it do not recur (the approach to rest), in whole numbers no more steps losing anything "
    "than the stock counts; a family balanced and dissipated on with a least loss "
    "rests the same way; whole numbers are Archimedean with least loss one, and the spine's "
    "descents falls_not_recurring and falls_stop_unrefuted, the laws that taking from a family "
    "dissipated on does not recur and is bounded by its stock over a stretch, and that standing "
    "stops changing are proved as this instance. "
    "WholeAmounts: no reading into the whole numbers takes every strict fall of an amount falling "
    "at every step to a strict fall, so dyadic amounts have none; the halving stock is new at every "
    "step, never rises and stays within one; a positive dyadic amount returned to with half of itself "
    "rises and stays below twice what it was. "
    "LeastLoss: dyadic amounts are dense and Archimedean, and in them a stock halving at every "
    "step loses at every step with no least loss and never rests; in layered amounts a stock "
    "falling by a least loss at every step lies beyond every multiple of it and never rests, and "
    "they are not Archimedean; the halving stock approaches rest and falls at every step; over "
    "finitely many configurations a process merging nothing loses nothing along a run, and so a "
    "law along an orbit, so a loss above nothing needs a merge; an amount read off configurations a "
    "list holds that does not rise falls strictly at most as often as the list is long, over any "
    "amounts, so its falls do not recur with no least loss, and with its not rising and its falls only "
    "not refuted that they stop cannot be refuted, along a run of every process too, and the "
    "halving stock's values are no list's; where every strict fall is by at least an amount above "
    "nothing and the amounts are Archimedean, every amount not rising stops falling, as in whole "
    "numbers, while dyadic amounts have no least fall and layered amounts are not Archimedean, and in "
    "both some amount falls strictly at every step; under a law merging nothing, possibilities no two alike "
    "stay so, and read by a part and a rest that tell them apart number at most the part's count "
    "times the rest's, so a part reset at every step needs a whole no list holds, as in Reset, whose "
    "part merges at every step while the whole merges nothing. "
    "InAmounts: totals over any amounts keep the order, split over addition and exchange two lists, and "
    "where each member's amount is at least another's and the totals are the other way each member's is; "
    "a world's standings, takes and gives read in any amounts, a family balanced with no amount made and "
    "dissipated on, whatever gives back all it takes taking nothing, has a total that does not rise and "
    "that falls strictly at every rise or fall of a member's level, so its changes stop, as far as can be "
    "refuted, exactly where its total's strict falls stop; a world whose active relata lie in the family, "
    "whose arising is embodied and whose family total stops falling rests from some step on, unrefuted, as "
    "does a world with a census, every relatum embodied, balanced, dissipative and enclosed from some step "
    "on whose census total stops falling, the enclosing family widened as far as can be refuted; a total "
    "read off configurations a list holds stops falling, and in amounts with no endless fall every such "
    "world rests; every world is a world in whole-number amounts with its own premises, and rests with the "
    "premises of the whole-number rest theorems and nothing more; along any amount falling strictly at "
    "every step a standing passing between two relata meets every other premise and arises and ceases at "
    "every step, and no list holds its levels, so where every world in some amounts rests none falls at "
    "every step, and in dyadic and in layered amounts some world never rests. "
    "Units: at a unit splitting into r t finer units across each step, arising needing an active "
    "giver holds with no condition on r, the law of one exchange holds with change read in the "
    "unit and fails read in raw counts, a need counted in the same unit as the level leaves support "
    "unchanged by the split, and laws counting a loss over a stretch need a fixed unit or the "
    "refinement counted as a giving. "
    "Imbalance: across a step a condition's level changes by what the flow gives and takes "
    "exactly where the flow balances there; counting the difference as the exchange of one "
    "more relatum, never active and requiring nothing, every flow balances, the flow balances "
    "on a family across a step exactly where that relatum neither gives nor takes on its "
    "members there, and the two representations are equivalent step by step: on a family "
    "across a step, only active relata giving, and only active relata taking and only what "
    "they draw on, hold of the extended flow exactly where they hold of the flow and it "
    "balances there; nothing is adopted. "
    "Entropy: in a balanced flow every change of a level is an exchange, so the history of a "
    "family's exchanges never shrinks and grows at every change, and an exchange followed by its "
    "reverse restores every level while the history counts both; under the first law, every "
    "closed family getting back at most what is taken from it, the reverse of an exchange is "
    "within the law exactly where the exchange loses nothing, and under dissipation no exchange "
    "is reversed; a carrier handing one unit back and forth in a finite, balanced, lossless and "
    "enclosed world exchanges without end, its configuration coming back every two steps, its "
    "history growing by one at every step and no quantity of its configuration rising at every "
    "change; a flow dissipates on a family exactly where, with a record counted as one more "
    "condition given to and never taken from, every exchange conserves the family with its record "
    "exactly and leaves the record at least one unit, and exactly where, recording each exchange "
    "at one unit, the family with its record gains nothing, both parts needed; under the first "
    "law the amount dissipated with the stock is conserved and is what the record receives; under "
    "dissipation it bounds the history, loss does not recur under the first law, and in "
    "proportion q what is taken is at most q + 1 times it; under the first law the configuration "
    "stays among the configurations of its stock, listed exactly, a family never revisiting a "
    "configuration changes across at most that many steps and rests, so unending change revisits "
    "and admits no quantity of the configuration rising at every change, a finite world that "
    "keeps exchanging carries its history in its configuration from no step on, and with the "
    "change a function of the configuration, rest after a change merges two configurations, "
    "merging none keeps change going and coming back, and never revisiting, under an arrow or "
    "dissipation, merges; one passing then rest rests without dissipation, merging; a record "
    "gathering one unit from a new relatum at every step under exact conservation, every step "
    "enclosed, rises without end in a world not finite. Read as instances of Recurrence: within "
    "the first law's bound the configurations recur, an arrow marks every change and stops it, a "
    "law merging nothing brings the start back, and the present forgets the kept history; a "
    "family's inflow, what each formation taking part gives it beyond what it takes from it, is "
    "zero exactly where the family gains nothing, and in a balanced flow the stock after a step "
    "with what the family loses is the stock before with what it gains, at most the inflow, and "
    "over a stretch the stock rises by at most the stretch's inflow.  "
    "Continuation: across a step a formation taking part conveys from one condition to another "
    "when it takes from the first and gives to the second, and a family is fed from beyond when "
    "something outside it is conveyed into a member; a step at which a family is fed from beyond "
    "is not inward, and with equality decided a step at which it is not is inward, so every "
    "draw-in law reads as being fed: under balance and dissipation a finite family without "
    "repetition, enclosed around from some step on, from which taking recurs, whose members rise "
    "at arbitrarily late steps or, read with one kind of relatum, in which embodied members arise "
    "at arbitrarily late steps, cannot from any step on be fed from nothing beyond it, while in "
    "the source's flow the pool is fed at every step and no fuel is conveyed from after its own step; "
    "formations can each take from a condition within what a step gives it while together they "
    "take more, taking jointly within what is given keeps the level, each step of joint excess "
    "lowers it by at least one, n consecutive steps of joint excess need a level of at least n at "
    "the start, and two formations each taking a unit with one unit given back admit no balanced "
    "web; where every formation giving to a condition depends on it at a need of at least m, only "
    "active formations give and activity needs support, a level below m stays below m at every "
    "later step and every formation depending on the condition at a need of at least m is "
    "inactive from then on, so joint excess that brings the level below m ends the renewal and "
    "every formation depending on the condition at such a need, a taker among them where it so "
    "depends; the same holds of a family of conditions read as one, where each step at which the "
    "family's uptake exceeds its replenishment lowers its stock by at least one and whatever gives to a "
    "member depends on some member at a need of at least m, the laws of one condition being its "
    "family of one, and a patch renewed by a neighbour within what is taken from it, its renewal not "
    "gated on it, ends with the neighbour read as one with it; as a renewer and two takers "
    "each taking within what the step gives all end after two steps, while with one taker all "
    "continue; a formation living on what a self gives ends when the self stops giving, and the "
    "self, requiring only its ground, continues; a formation active for two steps with every "
    "dependence met while it lives ends the renewal of a shared condition, and another formation "
    "depending on it ends after the first has ended, while without the first the others "
    "continue; and a clearer active at every step, each condition it depends on renewed, fed from "
    "beyond and taken from jointly within what is given, draws down the habitat of a "
    "dweller, which ends, the clearer's event undermining it. No ethical predicate occurs. "
    "Conveying runs a family down by a step for each stage; regulation from one side holds a level from that side only, gated renewal its case. "
    "Admission: levels admit a formation at a step when they meet every requirement it then has, "
    "and support is admission by the levels that stand; where a formation's requirements do not "
    "loosen across a step it gains support only if a condition it requires rises, and where they "
    "do not tighten it loses support only if one falls; in a balanced flow where only active "
    "formations give and activity needs support, every rise is given by a supported formation, so "
    "support is gained only where a supported formation gives to a condition required, and where "
    "no member of a family is supported, requirements do not loosen and only members give to what "
    "members require, no member is supported again, and of the whole nothing is supported or "
    "active again, each premise having a consistent countermodel; a part, a decided family of "
    "formations, is withheld by leaving the rest of the exchange as it was, the levels balancing "
    "that flow from the same start are unique where they exist, and at every step each level with "
    "what the part has taken from the condition is the level without the part with what the part "
    "has given it; where up to a step the part has given each condition a formation requires at "
    "least what it took, the formation is supported wherever the levels without the part admit "
    "it, and where it has taken at least what it gave, the levels without it admit the formation "
    "wherever it is supported; exactly, a formation is supported at a step when, on each "
    "condition it requires, its need with what the part has taken up to the step stays within "
    "the level without the part with what the part has given; a level path includes another when "
    "at every step it admits every "
    "formation the other admits, a preorder, and exceeds it when at some step it admits one the "
    "other does not; a part giving each condition at every step at least what it takes closes "
    "nothing, one giving no more opens nothing and one giving exactly what it takes changes "
    "nothing; a giver from beyond widens, its levels including and exceeding those without it, "
    "and a conveyor's part is mixed, each level path exceeding the other. No ethical predicate "
    "occurs. "
    "A need with a cap is harmed by too much as by too little, the band exact on both sides; what does not change gives no arising. "
    "Support gained ever later is passed on by formations that gained it later. "
    "Exclusion: where renewal is given only by formations depending on what they renew, a "
    "formation taking all that is given to a condition makes every other taker a joint excess, so "
    "full taking alongside another taker for as many steps as the level allows ends every "
    "formation depending on the condition at such a need, the full taker included; a full taker "
    "that continues leaves no other formation taking from the condition through a window as long "
    "as the level, a formation active only while it takes from it is not active through such a "
    "window, and one whose activity does not resume once it stops ends; taking jointly within what "
    "is given keeps the level and, where the formations depend on that condition alone at needs "
    "it met at the start, every formation supported; of a renewer and two takers, all end where "
    "both take two, the renewer and the first continue where the first takes all and the second "
    "ends, the ending also following from the law, and all three continue where each takes one, "
    "while the levels of the last two courses admit every member at every step; where a part takes "
    "jointly more than is given, the joint taking exceeds it whatever any other formation takes, so "
    "as many such steps as the level allows end every formation depending on the condition, and with "
    "need one two such flows agree on the condition from then on, however a member's act differs. "
    "No ethical predicate occurs. "
    "Division by exclusive footprints keeps the joint draw within what is given, so under balance the level stands. "
    "Exhaustion: a take that is more than now at each of n steps has risen by at least n, so from "
    "a condition given at most B at each step it takes all that is given after B + 1 steps and "
    "takes more than is given; under balance such taking does not last as many steps as the level "
    "plus one, so a formation that while active takes part with a take more than now is not active "
    "through a window of B + 1 steps and the level plus one, and one whose activity does not resume "
    "once it stops ends, with no need supplied; where renewal depends on what it renews and the "
    "seeker stays active while the condition meets a need, the level falls below that need within "
    "the window and every formation depending on the condition there is inactive from then on; of "
    "a renewer and a taker whose take rises by one at each step, the taker takes all that is given "
    "from step one and ends at step four while the renewer continues. No ethical predicate occurs. "
    "Regions: within a region of formations levels admit everything other levels admit there, and "
    "beyond it some formation the other levels admit these do not; inclusion is admission within "
    "the whole at every step, what holds within a region holds within every region inside it, what "
    "is lost beyond a region is lost beyond every region inside it, nothing lies beyond the whole, "
    "what holds within the whole leaves nothing lost beyond any region, and within one formation "
    "what holds is its own admission; with the clearer's part withheld the levels without it "
    "exist, the clearer is active and supported at every step and within itself and the source "
    "the levels with its part admit all that those without it admit, while from the third step on "
    "the dweller is admitted without its part and not with it, so over the whole its part opens "
    "nothing and closes the dweller; an event is within renewal over a region of conditions when "
    "it is active and the step keeps every dependence on every condition of the region it takes "
    "part in; renewal at a step is renewal over every region, renewal over a region covering every "
    "condition the formation takes part in is renewal at the step, and renewal over a region "
    "covering every condition it requires keeps its own support where its requirements do not "
    "tighten, while the clearer renews over its resource at every step and undermines at step "
    "one, and a formation renewing over a region omitting a condition it requires undermines its "
    "own dependence by its own draw and loses its support. No ethical predicate occurs. "
    "EventualWidening: a level path eventually widens another where from some step on it widens it on "
    "every tail, read on the web from that step; its order laws are widening's, it never reverses "
    "widening, widening or eventual widening is transitive, and it reads only tails; along a continuation "
    "a course keeps widening where nothing admitted is lost and something keeps being opened, by name over "
    "a listed type none does, and one that does eventually widens a range admitting alike on what it "
    "admits at some step. "
    "EventualWideningInstances: on the sequences of levels, where some course eventually widens a second, "
    "eventually widening it and its complement are dense, neither verifiable nor refutable, and insulable "
    "by a practice fixed by the record; a course whose admissions are listed eventually widens nothing; "
    "witnesses of a burst and a rising course mixed over every step with the rising course eventually "
    "wider, of a saturated course widening one that keeps widening, of a lag that eventual widening "
    "cannot order, of a merging continuation, of one range with two carriers, of a closed cycle opened by "
    "the opened with no widening, and of ranking by carriers reversing widening. "
    "KeepingWidening: a course keeping widening by name on the actual levels, what its formations require "
    "fixed within a finite family, lists steps with pairwise distinct configurations of every length, so "
    "the family's stock passes every bound and rises at arbitrarily late steps, and under the first law "
    "the rest gives it net or it is open at arbitrarily late steps; a finite balanced world under the "
    "first law has no such course; under upkeep its takers are more without end, and with balance its "
    "replenishment, and with bounded giving its renewers, are bounded from no step on; opened by the "
    "opened within a recency bound, the form the uniform law of support passing on gives, with its "
    "laws, the first form's independence from it and the restated witnesses; the map reads nothing "
    "lost as an endless line of the admitted pattern, by name kept and never wholly generating, and "
    "along carrying on or passing support a carrying renewal is a passing of support, every supported "
    "endless line wholly generating where supports are brief; under the World premises nothing keeps "
    "opening along passing of support; along any reading containing carrying on of the supported, keeping "
    "opening needs a beginning after every step, a carrying renewal along passing, and where a list holding "
    "what is required is dissipated on nothing keeps opening; within a kind the kind relay keeps widening "
    "with 全生成 at two orders while what it can form by name only returns; wherever a uniform horizon is "
    "known, the kind grain degenerates, the kind instance of the map's degeneration law; witnesses that "
    "each premise is needed. "
    "WideningOnTheMap: on a course's moments, keeping widening is 全生成 at nothing lost and the same "
    "possible, both ways under two premises, a representation since nothing lost is widening's inclusion "
    "half; with the classes fixed apart it is 全生成 under the one that loses nothing, a moving possible "
    "having the one and not the other; for every chain the forward direction is exactly weak excluded "
    "middle and the converse exactly excluded middle; on the World by name, each admitted formation is "
    "kept on the occurrences and the course's moments are 全生成. "
    "ComparingCourses: two rankings crossed by widening close a cycle on every web, so on a web of "
    "formations on two sides no strict partial order containing widening ranks every course keeping "
    "widening by name from the first step above every course that admits alike, was wider up to the "
    "first step and is mixed with it; the one-pair form needs the exchange of sides, the reverse ranking "
    "is consistent, by scale among others, and where the static course's admissions are listed the "
    "ranking is a strict partial order containing widening on every web; infinite width does not "
    "suffice, and along a merging continuation listed static courses close the cycle; a transitive "
    "relation joined to the strict part of a transitive relation containing it is transitive, so "
    "widening joined to the strict part of inclusion with a lag, uniform, varying with the formation, "
    "for each admission or along a continuation, and widening or eventual widening joined to the "
    "strict part of inclusion with a lag from some step on, are strict partial orders containing "
    "widening, and each decides the lag of a course keeping every formation of another one step "
    "later; the lag by name reads names across "
    "steps, along a continuation it is unchanged by every re-identification carrying it; on the "
    "own-condition web widening with a lag and eventual widening disagree, so no strict partial order "
    "there contains both, and the tail order ranks a course above one that admitted what it never "
    "admits; keeping what the other keeps is met by widening or widening with a lag, by the order of a "
    "lag varying with the formation and by the tail order, not by the order of a lag for each "
    "admission, and leaves the two-sided pair unranked both ways. "
    "ReachableRanges: what a course keeps reachable, read on any process through what each "
    "configuration admits; a configuration covers another where every course from the other is "
    "included offset for offset by a course from it, a preorder, and widens what can be reached over "
    "it where it covers it and some course from it is included by none from the other, irreflexive "
    "and transitive; covering implies inclusion now, so widening what can be reached never ranks a "
    "configuration above one that starts a course and admits now what it does not, a premise that is "
    "needed, nor does the lexical order with the realized courses starting at their configurations; "
    "on a determined process "
    "widening what can be reached is the strict part of range inclusion of the two courses; widening "
    "what can be reached, or covering with some lag and covered back with none, is a strict partial "
    "order containing it that never ranks a configuration above one covering it and along a course "
    "ranks a successor above its predecessor exactly where same-offset widening does; on one witness "
    "it ranks a climb above a configuration wider now where same-offset widening is silent, on "
    "another it is silent both ways, and both orders satisfy C, so its verdict there is a requirement "
    "beyond C; the whole "
    "possible is realizability within moves, along a course nothing is added to it, and where "
    "reachable configurations start courses covering carries it, a configuration starting no course "
    "being covered by every configuration; with a lag of one step every configuration of a course "
    "covers its successor; a chain keeping widening is held by no list, keeping widening by name "
    "being exactly such a chain, so along a course the possible within a horizon keeps widening only "
    "where no list holds the whole possible, which does not suffice; on a branching witness realized "
    "widening and "
    "widening what can be reached rank a pair oppositely; covering is inclusion of the ranges some "
    "course includes, dominance for every upward-closed criterion and carrying profiles on the frame "
    "of courses, and widening what can be reached is extension on the frame of reachable ranges; "
    "covering cannot see when a commitment is made, and on a witness the bundles realizable within "
    "every bound do not determine what can be reached together. "
    "HeldPossible: where the possible grows, read on any process through what each configuration "
    "admits; a move adds nothing to the possible under its process, so where that possible keeps "
    "widening along a course, from every step some bounded stretch is not made of its moves, and "
    "along a course that comes back to one configuration without end nothing keeps widening; the "
    "possible with a part held, under the moves holding the part, is included in the whole possible, "
    "grows only across a step changing the part, gains nothing from the step at which the part stays "
    "for good, and keeps widening only where the part changes without end, located where holding is "
    "decided, and no list holds the whole possible, which does not suffice; on the root the moves "
    "holding a relation are its continuations and what they reach is the start or its line, and for "
    "a class holding it move by move is holding it as at the start, not in general; a rule changing "
    "its own rule keeps it exactly where the rule leaves it, so the possible with the rule held keeps "
    "widening only where the rule changes without end; reach over a sequence of relations growing "
    "coarser that each step meets lies on a line under one of them, so every possibility of a tower "
    "of rules with no top, each move keeping the rules from some height up, is had with the rules "
    "from some height up held, while a tower changing every rule at once has a possibility needing "
    "the whole tower; where the possible with the rules from a height up held keeps widening, moves "
    "above that height recur, and every origin of it passes such a move; on witnesses the possible "
    "relative to a raised rule, and relative to every height of a tower copying down, keeps widening "
    "while every formation stays possible and every moment ceases under what is held, and with the "
    "rule raised at every other step renewal without end holds as well. "
    "Tasks: constructor theory's tasks and what performs them, read on any process divided into a "
    "performing part and a substrate; a region of the part performs a task where each of its states is "
    "had with every legitimate input and the process reaches from each an output with the part in the "
    "region again, which is having an output possible with the part in the region, invariable where "
    "the successor is fixed at what the presented configuration reaches, with no halting; delivered "
    "with the part held at every move, a task is delivered, not conversely, as on a catalytic cycle "
    "whose task has an impossible transpose; one region composes a regular pair in series, and two "
    "compose in series and in parallel where each delivers by the moves holding what the other uses, "
    "which is sufficient and not needed and which interleaving gives, possibility read in each "
    "process; within one interleaving on one substrate, and where a delivery changes what its task "
    "does not list, a regular pair of possible tasks can have a composite performed by no region of "
    "any reading, and with no performing part a pair not regular can too; on two substrates passing a "
    "unit the additive pattern of a conservation law holds for readings of the other substrate, and an "
    "invariant read as the performer performs each single task; on a tower of performers with no top "
    "every delivery and every making of a performer from a natural configuration is had with the "
    "performers from some level up held; what can be done with the part held grows only across steps "
    "changing the part; and a delivery adds nothing to the whole possible, while widening what can be "
    "reached follows deliveries in neither direction: on what a configuration reaches the lagged order "
    "is same-offset widening, which ranks a delivered output above its input on one witness and below "
    "it on another, and where no course starts covering ranks nothing while the whole possible can "
    "narrow strictly. "
    "Causal growth: causal sets read on the root and on processes. A link of the reach of a relation is "
    "a step of it, so every net whose reach is a relation contains its links; on a naturally labelled "
    "relation with decidable precedence every pair is reached by links, and with transitivity "
    "precedence is the reach of its links; deciding what lies between cannot be dropped (excluded "
    "middle), and on omega + 1 the top is preceded and never reached by links. Sequential growth, each "
    "birth a new maximal element whose past is a stem, holds the past, so the possible with the past "
    "held is the whole possible, and on every course from a causal set what can be born next, the "
    "stems, keeps widening. Of two configurations of one size the stems of the first are included in "
    "the second's exactly where the second's precedence is included in the first's, so of two courses "
    "from the empty set one includes the other's stems exactly where its precedence is included in the "
    "other's, and widening adds no continuation of any class read on precedence; finding the pair a "
    "widening loses is excluded middle, and most of these comparisons fail without the empty start. "
    "Read on what continues the inclusion reverses, no strict order contains both widenings, and read "
    "on both, courses differing by a pair are mixed. No configuration renews without end; of the extremes' "
    "limits only the chain's does. Read on links a finer class can gain or lose continuation by "
    "widening, and up to relabelling the kinds of birth do not reverse precedence. "
    "Presence: the present on causal-set growth, read as the maximal elements of what a course has born. "
    "The renumberings of a causal set keeping precedence are exactly the orders of birth of the courses "
    "growing a configuration of its kind, and births of unrelated elements commute and only they. With "
    "precedence decided, an element is born before another on every course exactly where it precedes it, "
    "so what is born no later than an element on every course is its past with itself, the largest relation every "
    "course respects; with precedence weakly decided, on some course exactly where the two differ and it "
    "is not preceded by the other. The present at a stage is an antichain, and with precedence weakly "
    "decided every antichain given by a test is one; two elements are present together on some course exactly where "
    "unrelated and, precedence decided, on every course exactly where they have the same future; a "
    "condition is present at the birth of what it conditions on some course exactly where it is a link "
    "below it (precedence weakly decided) and on every course exactly where that is the one element it is "
    "linked to (no decision). Asked of every causal set, each calibrated decision is exactly excluded middle or its "
    "weak form. On Wuthrich and Callender's four elements their relation, kept by every automorphism, is "
    "the past with the pair present together on every course, and elsewhere that join need not be "
    "transitive. Each main law is also stated on the courses of the growth themselves. "
    "Reordering growth: the exchanges of a world's stretch from its first step, ordered by the order of "
    "joined exchanges, form a causal set whose natural labellings are the renumberings keeping that order, "
    "so where the footprint contains the exchanges the numberings a world's reorderings give the stretch "
    "are exactly the orders of birth of the courses of causal-set growth of its order of exchanges, and the "
    "laws of presence on that growth hold on the World's reorderings by instance, each with its decision; "
    "joining decided on the stretch decides the order of exchanges. On the world as it is an exchange is "
    "present when another is taken exactly where it precedes it and no exchange between is joined to it, "
    "and then, where the footprint contains the exchanges, it leaves every relatum it touched as it left "
    "it, on the world and on every reordering on which it is present; two worlds show the converse fails, "
    "through a dependence and by moving a relatum and moving it back. "
    "Free-energy guarantees: under a descent moving every cell by one rule from its own state and a field that "
    "reads no cell's number, cells alike at the start stay alike, and with the field exchangeable the descent "
    "commutes with exchanging neighbouring cells and the minima of a free energy symmetric in the cells, among "
    "configurations of one number of cells, come in exchanged pairs; a member outside the rest, choosing the "
    "amount whose predicted level lies nearest its preferred level, has its need end whatever its model where the "
    "rest outruns a gated renewal; holders of one model, each taking its choice of least risk at its own store, each "
    "store at its set point, end the shared renewal, and three regulators of the shared level end it at once. "
    "The blanket: on a determined law of internal, sensory, active and external parts, the internal and active "
    "parts reading the internal, sensory and active, the sensory and external parts the sensory, active and "
    "external, the agent's course is fixed by its start and its sensory course, so a determined policy is a "
    "selection through the sensory course, bounded by what the sensory part reads of the world; with any model "
    "and policy, a supply read by threshold only is unseen before the break registers, the witness's blanket "
    "being the World's coupling by threshold; the point weighting on a listed outcome is conditioning on it, "
    "under which it is of least surprisal, and a listed outcome is forbidden exactly where its weight is nothing. "
    "The blanket at a steady state: on natural weights of internal, blanket and external states, conditional "
    "independence given the blanket, shares under restriction to an external record, follows on listed states from "
    "the joint weight factoring given the blanket, the cross form there, and gives both back on listings listing "
    "each state once, product weights at one blanket state its case; "
    "where the internal moves are in detailed balance with a positive weighting, within one closure of moves present "
    "at positive rate at every external state, each such move's rate ratio reading no external state, the weighting "
    "is in cross form, no steady state assumed, and a positive weighting in cross form in detailed balance has its "
    "ratios reading no external state; witnesses: a lag relay whose steady weights are not independent, a turning "
    "chain circulating with them independent, rates reading the external state with them independent, moves reading "
    "it without, a synchronous copy independent when exact and not with a miss, a blanketed run's occupation "
    "weighting not in cross form, and the cross form on listings not covering the types without it over the types. "
    "A formation's couplings as its blanket, and when a blanket constrains: where a formation's couplings give the "
    "values of what couples into it, any model fed by them, with any policy and environment, is by construction the "
    "agent of a blanketed law whose sensory course is the formation's own course through its couplings, two of its "
    "courses from one start alike on the blanket before step n + 2 exactly where their level histories are alike "
    "through the couplings up to n, a reading of its internal course in the open loop a selection through them, the "
    "threshold witness's join its case; the law a family shows has a part depending only on a reading exactly where "
    "the family is consistent under the reading and the part, and is determined part by part exactly where the family "
    "is consistent part by part; with parts reading the course every family is the course family of a blanketed law, "
    "the step alone not enough; the constant reading of the configuration gives every family a law determined part "
    "by part, the whole configuration exactly the families whose law is determined, any injective reading only those "
    "and not always; the run whose internal part's next state is whether the external part, cycling through three "
    "values, is at its first is the course of no blanketed law on its four parts. "
    "A formation's level as the internal part, along one run with the step as the external part: a course is "
    "admitted by some law determined part by part exactly where its agent is consistent, at any two steps alike on "
    "the internal, sensory and active states the next internal and active states agreeing; on a balanced run read "
    "with a formation's own level internal, a value across steps of what couples into it sensory and its act "
    "active, the condition is that, at any two steps alike on its level, its admission, the levels coupled into it "
    "and its act, what is given to it at one step plus what is taken from it at the other is the same with the "
    "steps exchanged and its next acts agree, tested only where these recur; a drain in three phases fails it, a "
    "drain and feed in two phases meets it. "
    "What seeking cannot separate: two hypotheses a likelihood ties keep their prior order given every record "
    "weighing something under them, the shares standing as the prior weights do; a course of seeking, each "
    "experiment chosen with a weight read from the course so far, weighs alike under a pair every experiment ties, "
    "so no seeking corrects an error every experiment ties, whatever the policy of choice; in a witness of three "
    "coins, seeking keeps the order the experiment reading agreement ties and turns it from the same outcome once an "
    "experiment reading both tosses is chosen. "
    "The free-energy bound in counts: for natural counts and natural weights over any listed hypotheses, the total "
    "count to its own power times the product of each weight to its count is at most the total weight to the total "
    "count times the product of each count to itself, from the arithmetic-geometric mean inequality in counts proved "
    "from a Bernoulli-type inequality, with equality exactly where the counts are proportional to the weights; in a "
    "generative model the total weight is the record's, the count beliefs at the bound are exactly those in "
    "proportion to the joint weights, and, with the hypotheses listed once, those at the shares given the record. "
    "Standpoints: a living claim is held when it lies in the own region of some position; where "
    "every living claim is held, significance of every living claim from every standpoint (living significance at "
    "claim level) is equivalent to S0 at every position with standpoint neutrality, using neither "
    "connection nor relational neutrality; with holding decided and every living claim reached "
    "through formed relations from a held living claim, it is equivalent to S0 at every position, "
    "standpoint neutrality and relational neutrality into claims no position holds; each premise "
    "has a consistent countermodel, every life held and valued only by its own standpoint with "
    "neither neutrality holding, a life no standpoint holds, and a reached life no position "
    "holds; S0 at every position carries significance along any relation into each position's "
    "own region, and on a connected whole where every position holds a living claim, S0 at every "
    "position with relational neutrality gives living significance at claim level without standpoint neutrality; "
    "read stepwise with each "
    "formation a position whose own region is its own events, every living event is held and living significance "
    "is S0 at every formation with standpoint neutrality; read with one kind of relatum, "
    "conveyance relates two events at a common step when something is conveyed between their "
    "relata, a relatum nothing is taken from or given to at a step is related to nothing there, "
    "the region of a finite family under balance and dissipation, enclosed around from some step "
    "on, from which taking recurs, is from no step on left uncrossed and so is no cut in the "
    "relations, and under relational neutrality valuing a relatum's event reaches the living "
    "event of what is conveyed into it, while interaction, living on and descent relate no two "
    "conditions at any steps, so the clearer's fuel and resource, crossed at every step, are "
    "related by conveyance alone, while under living on the resource's region, which the clearer "
    "lives on, is no cut either; the clearer's own event that undermines is not living, so S0 says "
    "nothing of it; where each formation holds and values its own events and the clearer values "
    "also the events that feed the condition its continuation requires, every life in the "
    "clearer's web is held, S0 holds at every position and each standpoint's significance is "
    "closed along feeding, while the dweller's living event has no significance from the "
    "clearer, so standpoint neutrality and living significance fail, and transmission out of the clearer's own "
    "region along the formed relations fails. No premise is proved and no ethical axiom is "
    "assumed. "
    "Significance: a significance says, for a standpoint, a step and a formation, whether the "
    "formation's continuation at the step has significance from the standpoint; the continuation condition is that "
    "no standpoint, step or formation restricts it, boundary neutrality for the significance of "
    "continuation, and a significance bounded by regions is the same rule inside a formed "
    "boundary and is not the continuation condition where some formation lies outside some region; under the "
    "condition, on every reading in which a claim's significance is that of a formation's "
    "continuation at a step, every living claim is significant from every standpoint, S0 holds at "
    "every standpoint, both neutralities hold and a seed exists wherever something lives, with no "
    "connection used, the stepwise reading, the reading of relations and the whole-run reading "
    "being such readings, and on the level paths of a web living significance holds with unindexed significance "
    "and the order that retains and adds what has significance from a standpoint meets C; a level path "
    "retains what has significance along another when it admits every continuation with "
    "significance the other admits, a preorder never added to by what it retains, and adds when "
    "it admits one the other does not; under the continuation condition retaining is inclusion and adding is "
    "exceeding, alike from every standpoint; the levels with a part retain what has significance "
    "without it exactly when the part's net draw stays within the margin for every continuation "
    "with significance the levels without it admit, the part loses one exactly where its net draw "
    "exceeds the margin, and adds one exactly where its net exchange brings within the margin a "
    "formation the levels without it do not admit; under the continuation condition the conveyor's part is "
    "unordered and the giver's part retains and adds; a drawer taking a condition's unit before "
    "any dependence on it forms is active and not undermining, yet its part closes a formation "
    "admitted at every step without it, and under the continuation condition loses a continuation with "
    "significance; where fewer continuations have significance more is retained, significance "
    "bounded by a region retains what is admitted within the region, and under the continuation condition what "
    "retains retains within every region; with each formation's significance stopping at what its "
    "continuation depends on, the clearer's part retains what has significance from the clearer's "
    "standpoint and loses the dweller from the dweller's, while under the continuation condition it loses the "
    "dweller from every standpoint, the levels without it admitting every formation at every "
    "step; where nothing has significance every level path retains every other, none adds, and "
    "living significance fails at any living event. The continuation condition is a hypothesis; no ethical premise is proved. "
    "An undermining event, through dependences holding across its step at no smaller need, leaves "
    "the levels exceeded by every level path meeting them after it, so a part keeping what can form "
    "does not undermine there; the preempting drawer's event is within renewal and its part still "
    "closes a possibility. "
    "A rule bounded in time is a rival of the continuation condition, and in the clearer's witness it permits what the condition counts as a loss. "
    "RelativePosition: a part's position against the others, kept as two counts, is zero-sum by "
    "counting across every change of amounts: a part's change is the opposite of the rest's summed "
    "change, no change raises every part, a rise needs another's fall, and every part can draw "
    "more while a position falls; n steps of joint excess, with balance, end at step T + n a part that "
    "then requires the condition at a need above the level at T less n and is active only while "
    "supported, whatever its position; with renewal gated the greatest parts end for good; "
    "Restored and Clearing show gated renewal and dependence needed. "
    "A least part is not above the average, and with no more in all more parts leave it no more; equal shares meet every need exactly where they meet the greatest, which gives more than the total need where needs differ. "
    "Interdependence: a formation's continuation is fed by another at a step when the other "
    "gives to a condition it then requires; a region closed under feeding holds every feeder of "
    "its members, and a formation's feeding closure, what lies in every closed region holding "
    "it, holds it and its feeders, is transitive and is itself closed, and nothing beyond it "
    "gives at any step to a condition a member then requires; under balance, with only active "
    "formations giving and activity needing support, a formation taking from a condition at "
    "every step at which it is active, while nothing supported gives to the condition, is "
    "active for at most as many consecutive steps as the condition's level at the start, and so "
    "does not continue, which holds where everything feeding it is unsupported; of two "
    "formations feeding each other's condition, one taking from both renews over the condition "
    "it requires and keeps its own support across the step while undermining the other, which "
    "is unsupported from the next step on, after which the first is active for at most one "
    "step more, while taking only their own both continue; in the clearer's web the region "
    "along dependence is each formation's feeding closure, the dweller lies beyond the "
    "clearer's, and everything within it is supported at every step while the dweller ends; "
    "significance bounded by a region retains as inclusion does wherever every formation the other "
    "path admits lies in the region or is admitted by the first. No ethical premise is used and the "
    "continuation condition is not assumed. "
    "BoundedSignificance: significance bounded by the whole is the continuation condition, and under "
    "the continuation condition significance bounded by a region retains as the condition does wherever "
    "every formation the other path admits lies in the region or is admitted by the first, so on "
    "every comparison where a formation's feeding closure is the whole, while in the clearer's "
    "web the clearer's part retains within its closure and under the continuation condition loses the dweller. "
    "The continuation condition is a hypothesis of the comparisons only. "
    "Care bounded by feeding from each step withdraws as feeding stops, and permits what the condition counts as a loss. "
    "Feeding: possible carrying of a positive amount given is characterized by positive standing "
    "throughout the stretch; same-step feeding is zero-delay feeding across steps; the least "
    "closure under feeding across steps contains the old feeding closure, strictly in Provision, "
    "and nothing beyond it gives to a carried condition a member requires; local balance "
    "characterizes meeting needs across a step and stretch, consumption beyond the initial level "
    "exhibits a supported feeder, and withholding a giving-only part preserves a need exactly "
    "within its cumulative margin; Redundant admits either feeder alone but withholding both with "
    "the rest fixed leaves no balancing path. No ethical premise is used. "
    "Feedback: a region is closed under a relation when whatever a member bears it to is a member, "
    "and a formation's closure under it, what lies in every closed region holding it, is reflexive "
    "and transitive, grows with the relation and is symmetric under a symmetric one; the feeding "
    "closure is the closure under being fed at some step; a formation is affected by another that "
    "exchanges with a condition it depends on, the influence closure is the closure under being "
    "affected and the reach closure the closure under affecting; two formations share a condition "
    "both take part in, by depending on it or exchanging with it, and the system is the closure "
    "under sharing, a class; the feeding closure lies within the influence closure, and the "
    "influence and reach closures within the system, each inclusion strict in a witness: in a "
    "trophic cascade wolves lie beyond a forest's feeding closure and within its influence closure "
    "and a formation far off beyond its system, and in the clearer's web the dweller lies beyond "
    "the clearer's influence closure and within its reach closure, which lies strictly between the "
    "clearer and the whole; where every formation takes part in one condition every system is the "
    "whole, where every formation depends on it and exchanges with it every reach closure is, and "
    "where at one step every formation requires it and gives to it every feeding closure is, "
    "significance bounded by it then being the continuation condition; two balanced flows that start a condition "
    "alike and take and give alike keep it alike, so a formation's support registers only its "
    "exchanges with what it depends on, and with a part withheld the levels agree on a condition "
    "at a step exactly where the part has given it, before that step, what it took from it; "
    "nothing beyond a formation's influence "
    "closure exchanges with a condition a member depends on, so a part whose members all lie "
    "beyond it registers nowhere within it, and the clearer's support is the same whether or not it "
    "clears the habitat while the dweller ends; a part reaches a formation before a step when a "
    "member exchanged, at an earlier step, with a condition the formation requires at that step, "
    "and what it has not reached is admitted alike with and without it; a part whose members lie "
    "within a region closed under affecting reaches only within it, the reach closure and the "
    "system being such regions; two significances agreeing at each step on what a part has reached "
    "compare the levels with and without it alike, and any significance covering what it has "
    "reached gives the continuation condition's comparisons, retaining exactly as including, both ways, and neither "
    "adding exactly where neither exceeds, adding being exceeding where significance is decidable "
    "and up to double negation otherwise; significance bounded by a region closed under affecting "
    "compares every part within it as inclusion does; the comparison of any two balanced flows "
    "that start alike is decided within what their difference reaches; with the deer's browsing "
    "held fixed the wolves' part narrows, against the flow in which the deer respond it is mixed, "
    "and where a part gives what others take the levels without it may balance no flow. The continuation condition "
    "is not assumed; the theorems reading significance under it (that bounded significance is the "
    "condition, and the witnesses' verdicts under it) are in BoundedSignificance. "
    "Cuts: removing links from a relation changes no closure exactly where every removed link's "
    "ends stay within each other's closure under what remains, and after a link is joined a "
    "formation lies within another's closure exactly where it did, or the other reaches one end "
    "and the far end reaches it; a formation that takes part in no link reaches only itself and "
    "nothing else reaches it, so attaching it changes no closure among the others; in a relation "
    "grown by attachment each link is listed once and removing any one leaves its ends apart, and "
    "after one more link is joined, cutting a grown link changes no closure exactly where the "
    "joined link's ends lie on its two sides; on the base, every system is what it is without a "
    "condition exactly where any two formations taking part in it lie in one system through the "
    "others, a condition with one taker is needed by none, a condition exactly two formations take "
    "part in joins their systems as one link would, a formation taking part only in a condition is "
    "alone without it, and one taking part in no condition has only itself in its system. No "
    "ethical premise is used. "
    "Testing: a formation registers its support, whether the levels admit it, and the levels of "
    "the conditions it observes; a condition it depends on and does not observe registers only "
    "whether it meets the need, an observed one its level, and observing more distinguishes more; "
    "a claim about level histories is refuted at a step when no history meeting it registers alike "
    "up to that step, only through a difference in what registers, never where it holds, and "
    "lasting; relative to a model, a class of admissible histories, refutation is refutation of "
    "the model and the claim together; without a model no finite record refutes a claim about what "
    "follows it, while relative to the level histories of a flow a formation observing a stock "
    "refutes at the first step every false claim that it comes to nothing, a wrong model refutes "
    "what holds and registration refutes the model; a judgment from registration is a common "
    "response over the formation's belief and is kept as later steps and more observation narrow "
    "it; the registration closure holds the influence closure, is that closure where the "
    "formation registers support only, and grows with observation and exchange; for two flows with the same formations present, balancing "
    "on each condition a member of a region registers, the region closed in both under being "
    "affected through what is registered, the levels starting alike there and each member "
    "exchanging alike wherever it has registered alike, every member registers alike at every step, "
    "and with the rest of the exchange fixed a part beyond the closure is registered within it at "
    "no step, a refutation there resting on a model of the part's exchange; with balance on what a "
    "formation registers and the exchange there following its registration, a difference stays as "
    "it was while the formation registers alike and changes only after the two webs' support "
    "diverges, a stock higher by d standing d higher at every step before which the lower web "
    "supported it; joint failure keeps the difference, observing the stock lifts the blindness, and "
    "where others respond to the stock a higher stock can end the formation first; on a prey "
    "bearing on itself a bite registers through support only where it brings the prey below its "
    "need; in the clearer's web the dweller's ending is tested by the dweller and not the clearer, "
    "a claim neither tests is tested by the two together, and a model fixing the start and the "
    "exchange idles registration; where the continuation is open no reading decided by a finite "
    "prefix is the whole-run classification. Balance is assumed only on the conditions registered; "
    "the response hypotheses are supplied; no ethical premise is used. "
    "Runaway: a policy through registration, with the rest of the exchange on what the formation "
    "registers fixed, is exchange following registration, so every such policy that keeps its "
    "support never uses a larger stock it does not observe, and one that has used it has lost its "
    "support at some earlier step; raising a stock keeps balance and dependence, and at every step "
    "at which a web supports a formation not observing the stock, the raise registers alike; so "
    "for every horizon up to which only that stock may fail, some raise registers alike wherever "
    "the web supports the formation and supports it up to the horizon, while observing the stock "
    "registers every raise. "
    "Response: where every formation outside a part exchanges alike across each step up to which it "
    "has registered alike, a supplied premise of which the rest held fixed is a case, every formation "
    "beyond the part's responsive reach, its closure under affecting what is registered, registers and "
    "exchanges alike, the difference between two flows reaches none of them and the comparison is "
    "decided within the reach; registering support only, with one flow, the responsive reach is the "
    "union of the members' reach closures; in the trophic cascade it is the wolves, the deer and the "
    "forest, and in a two-party loop the difference returns to the part's own support. "
    "Counterfactual: where the rest exchanges by a law reading what has stood, two balanced flows in "
    "which the part acts alike, starting alike, are one flow; the law generates a course, the orbit "
    "of one determined law on the stage and the history so far, which balances exactly where the law "
    "never takes more than stands and is given; the counterfactual of an act is the course it "
    "generates; where the law reads only what each formation registers, the rest responds through its "
    "registration in any two courses, and with finitely many conditions every law of what has stood "
    "reads through what it is sensitive to, the least registration; the comparison is then decided "
    "within the responsive reach with neither the second flow nor the response supplied; the course is "
    "a trajectory of the standard model whose input is the part's move, an act not taken an "
    "intervention; over one kind of relatum the course is a world of the unfolding, running by the "
    "law of exchange exactly where feasible; a determined law steps beyond what a run shows exactly "
    "at the moves the run never takes, so the course's history shows its law and the moves beyond it "
    "are the counterfactuals; with the part's act formed by a law on the configuration, a run of the "
    "closed process is the course. "
    "Propagation: in two balanced flows the difference of a condition's levels changes across a "
    "step by exactly the difference given less the difference taken, so its gap is at most its gap "
    "before with the gaps of every exchange with it; an exchange is coupled to a level with strength "
    "at most k where, under two histories differing in that level only, it differs by at most k "
    "times that level's gap; for a law of what has stood strength zero is insensitivity, strengths "
    "add up over levels changed one at a time and bound a part's share of a move, and a law giving "
    "the square of a level has no finite strength; where the rest follows such a law every gap is "
    "at most the carried amount, the course of the carrying law from the starting gaps and the "
    "part's gaps, which has those strengths and attains it, so the carried amount is the most "
    "difference that can arrive; it is positive exactly along a route in time of positive "
    "strengths, a route of TimedResponse's spread where the strengths are registered, and where no "
    "route reaches the levels agree; carried amounts add and grow with the gaps and strengths; a "
    "unit relayed at twice its level arrives as 2t by step t + 1, and a loop of strength one gives "
    "2^t. "
    "ListingRefutations: the refutation laws of Continuation, Dissipation, Roles, Resolution and "
    "Standpoints hold of every family however listed, with no Distinct and no decided identity, "
    "from not_of_listsOnce and the membership of what they read. "
    "RegimeMargin: under a standing draw H with giving g read off what is left, a level below H + y, where "
    "giving falls short of H below y and nothing gives from nothing, falls at every step while positive and "
    "is nothing after as many steps as it stood; from H + y up to a top the step keeps, with giving meeting "
    "H from y up to it, the level never falls below its start, so the condition ends exactly from below "
    "H + y; with giving stopped below a need m, the least level meeting a positive draw is at least m, "
    "above m exactly where giving at m falls short of the draw, and rises with the draw where giving does "
    "not rise; giving lowered by the regime gives a least level no lower, higher exactly where the lowered "
    "giving falls short at the old one; with joint giving subadditive above m and no greater than either "
    "draw's, the rises of the least levels meeting H1, H2 and H1 + H2 satisfy a + b <= c + 1; "
    "the level stays at or above b while b + H n <= x and, with giving at most Y <= H <= b, falls below b "
    "within any n with x < b + (H - Y) n; witnesses Concave (strictly super-additive) and Peaked (each "
    "draw holds alone, together they end the condition from every level); where giving adjusts, "
    "a law A of what is left and of the recent giving on the state of level and recent giving, the "
    "regime's step is the case A e r = g e; where A e H = H exactly where g e = H, a state at or "
    "above H is left as it is exactly where its recent giving is H and the regime's step leaves its "
    "level, and its run stays where it started exactly where the regime's run from its level does; "
    "with the recent giving below H and A below H where the recent giving and g are, a level below "
    "H + y is nothing after as many steps as it stood where A gives nothing from nothing, and with y "
    "positive at most H from x - H steps on whatever A gives from nothing; with the recent giving at "
    "least H and A at least H where the recent giving and g are, a level from H + y never falls "
    "below its start, up to a top the step keeps or with no top where g meets H from y on; the "
    "condition ends exactly from below H + y where the recent giving is below H exactly there; any A "
    "between the recent giving and g keeps both sides, so the point is exact on its state, and rests "
    "at H exactly where g gives H where A moves wherever it differs from g, so its runs rest only at "
    "the regime's point; Crossing: under giving gated at two and a draw of three, the frozen rest "
    "A e r = r, between the recent giving and g, stays at four with recent giving three, A moving "
    "one unit toward g has the level at nothing from the second step on from five with recent "
    "giving nothing and at or above seven from the second step on from four with recent giving six, "
    "where the regime's step ends the condition from four and holds it from five; where g rises, a "
    "run of the regime's step within a band up to hi is still from some step at most hi, and where "
    "A rises in both arguments and the step keeps every state up to hi at a level up to hi, every run "
    "from such a state is still from some step at most 3 hi + 3, at recent giving H with a level the "
    "regime's step leaves, or below H with level and recent giving equal and A 0 fixing them, since "
    "a step raising neither or lowering neither both brings the recent giving toward H; Alternation: "
    "g 0 = 2 and nothing from more keeps levels up to two under a draw of one yet its run from one "
    "alternates between one and two; under the gated giving with no band the run from five rises by "
    "one at every step; A = 1 rests at one with recent giving one under a draw of two; where A "
    "rises in both and keeps a band up to hi, a state below one whose run rests below H rests below "
    "it too, decided at step 3 hi + 3, so for each recent giving r up to hi the runs from levels up "
    "to hi rest below H exactly below threshold r, which does not rise with r; below it a run rests "
    "on the line where level and recent giving are equal, from it on at H with a level the regime's "
    "step leaves; under the regime's step threshold r = H + y; Notch: giving two from one and "
    "nothing elsewhere, under a draw of two, rests from four at nothing and from three at three; in "
    "any linearly ordered amounts with a draw (Drawn) a rising adjustment's step keeps the order of "
    "states, from the first step a step neither raising nor lowering both climbs or sinks toward H "
    "and the next such step is of its kind, ordered steps stay ordered, a run within a band stays "
    "there, and the rests are H's point or below H with level and recent giving equal; whole "
    "numbers are an instance. Two conditions under draws H1 and H2, each giving from what is left of "
    "both (Coupled): under mutual support the coupled step keeps the order of states and a condition "
    "ending from a state ends from every state below it; within a band, mutual support gives within "
    "each draw and in whole numbers a run is still from some step at most 2 hi + 1, the first "
    "condition ends exactly below a threshold in its partner's level, and the threshold does not "
    "rise as the partner rises; a condition giving nothing where nothing is left of its partner "
    "falls by its draw once its partner stays within its draw, and under dependence both ways the "
    "two end together; mutual inhibition within a band of two breaks the order of fates, and "
    "outside a band a pair each of which ends alone moves between (2, 3) and (3, 2) for ever. "
    "A web of any number of conditions, indexed by any type, each giving from what is left of all "
    "(Coupled.Indexed): under mutual support its step keeps the order of states and ending is "
    "down-closed; a condition giving nothing where nothing is left of another drains once the other "
    "stays within its draw, and along every chain of dependence, with positive draws, the end of one "
    "ends everything downstream of it; the pair is the web indexed by Bool and its laws of order, "
    "ending and dependence are read off the web's; three conditions in a chain cascade, and a zero "
    "draw on the chain stops it; in whole numbers, for finitely many conditions listed by a list "
    "covering them, under mutual support and a band up to hi, stated condition by condition, "
    "each gives within its draw, what the draws leave never rises, the run is still from some "
    "step at most the conditions' count times hi with one, whether a condition ends is decided "
    "there, each condition's point of no return given the other levels is a least level up to "
    "hi + 1, exact, every state having its fate by it, and it does not rise as any other level "
    "rises; the pair's rest and thresholds are these read for two; beyond a band, where the run "
    "stays within B, it comes back within (B + 1) to the conditions' count steps and repeats, so "
    "whether a condition ends is decided by a finite check where each giving reads what is left "
    "condition by condition, and under mutual support each point of no return is exact and does "
    "not rise as any other level rises wherever the run from the top level stays within B; these are "
    "stated for any law of states read condition by condition, a law keeping the order of states so "
    "reading them; a web with a recent giving, each condition holding its level and what it gave last, "
    "keeps the order under mutual support, the plain web and the adjusted regime its cases, and a "
    "giving ramping with what was given has its threshold fall from four to three as its last giving "
    "rises. "
    "RunTurns: where a run turns. For a relation decided on every pair, where it holds between a run's start and its "
    "next state and fails later between adjacent states, some earlier adjacent pair on the run has it holding and its "
    "images under the step failing it; on whole numbers a run that first does not fall and later falls names two levels, "
    "the lower first, that the step carries the other way, and on a regime two amounts left at which more left is given "
    "less. A step that reverses the order on a band up to hi and keeps the band brings every run starting within it to "
    "rest or period two from step hi + hi; on the regime under a draw of one, giving three from nothing and nothing from "
    "more, the run from one has period three and the step neither keeps nor reverses the order. "
    "RingTurns: a ring of conditions, each answering the one before through its own link, has a level "
    "come back after one circuit through the loop's return map; on a band where each link keeps or "
    "reverses the order the loop's sign is the parity of its reversing links, an even loop returns "
    "every condition one circuit later and an odd one two circuits later, each from a stated step on, "
    "both bounds attained, and the one-link ring is the run of its link. "
    "BandRest: a step that keeps a relation never turns a run that starts in it (the closure law on the region where the "
    "step stands in the relation); a step that keeps the order of whole-number levels up to hi and keeps them within hi brings every run "
    "starting within the band to rest within hi steps; the regime's rest law is its case. "
    "DrawHistory: with giving from nothing, an inflow, and the draw changing from step to step, a level the draw "
    "takes whole is the inflow at the next step; a level at the inflow stays there while every draw is at least the inflow, "
    "and one later elsewhere had a lower draw in between; a draw above every giving up to hi brings every level up to hi to "
    "the inflow; under one draw holding a band above the inflow the draws before decide the level; a witness on levels "
    "up to eight. "
    "RoomNet: one rule makes the nets of an unheated room and two thermostats: a level in whole units moves "
    "one unit a step toward its surroundings, at the set level m while the window is shut and at 0 once it "
    "opens, and a heater reading the level after that exchange gives c wherever it is below m; the window's "
    "opening is in the net as an alternative, and the rooms are compared as rules side by side. While no "
    "window opens every room at its set level is one core class at the level, at every margin; with the "
    "window in the net, at every positive margin, the level's first stage tells the unheated room from every "
    "heated one; under warm or not, at a margin of n + 1 draws, stage n holds and stage n + 1 tells them "
    "apart, and two heated rooms stay one core class; the branches the toy of testing stipulates are the "
    "rule's at a margin of one, and its verdict follows. At a margin of three the overshooting thermostat is "
    "a model case of the mixed region, and the unheated room keeps and reaches an end and, once open, "
    "degenerates while renewing; at every positive margin the matched thermostat is 全守, as every room is "
    "while no window opens, and warmth is constant exactly where the heater gives and, from a margin of two, "
    "unended exactly there; across rooms the converse of «有常则往不穷» fails. "
    "RoomRuns: with the window open the rooms' rule is RegimeMargin's step with the heater's giving, so "
    "the unheated room is cold from its margin's step on, at a positive margin the matched thermostat holds "
    "its set level, and at a margin of three the overshooting course is Alternation's run shifted by two "
    "though holds's condition fails for it; none of these three courses keeps widening; read on its moments "
    "the overshooting course is 全生成 and no moment of the unheated course, or of the matched one at a positive "
    "margin, is; a coarse line is the possible with warmth held. "
    "ReaderRebuilding: one rule makes a family of nets of a level and a reader of units by age, rebuilt "
    "from the level, the supply, nowhere needed or nothing; where it is rebuilt from the level a present "
    "reader is present after a supplied step from every level, under a cut it is present after k + 1 steps "
    "from every level of at least 2 (k + 1), and its end is at an empty stock and closed under the net; "
    "rebuilt from the supply or never rebuilt it ends at its span from every level; the stock buys time "
    "under a cut exactly where the rebuild draws on the level. "
    "RuleRebuilding: one rule makes a family of nets of a quota, a level and holders and others by cohort, "
    "the rule taught by members, from outside or not at all, others entering past a door of a strength per "
    "teacher; from the steady state the rule is held at every step exactly where teaching fits a tenure, "
    "the quota is at least one and the take fits the renewal; a region is closed under a revision inside it; "
    "no holder comes from no holder; the steady state and open entry are two tests, each its own; and at a "
    "teaching age of one less than the tenure, held and empty cohorts rotate and the rule is held exactly "
    "where their joint take fits the renewal. "
    "Regulation: with balance, the joint exchange is within the gap to m on both sides exactly "
    "where the next level lies between m and the level; within the gap and opposing on both sides "
    "the level settles at m within its gap; beyond it an opposing exchange crosses m, a witness "
    "oscillates without end, and one side alone leaves the level away; a rule reading l steps late "
    "keeps no band narrower than 2 (l + 1) d under a drift of d a step, the late return keeps "
    "exactly that, and the late relay leaves both ends of its band without end exactly past "
    "b + 2 <= a + (l + 1) M, the runs of the relay existing where (l + 1) M <= b + 1. "
    "Overcorrecting never rests at m; formations each opposing on their own condition make the joint exchange regulate it, and a family whose conditions are each so regulated settles in total with nothing reading the total. "
    "ReadingSchedule: a schedule keeps a condition within the margin m against every balanced "
    "flow's draws of at most d a step, on that condition alone and withdrawn l steps after a step "
    "at or after the draw's start that reads it, exactly where it reads it within every a steps, "
    "for (a + l) d <= m < (a + 1 + l) d, several conditions kept at once by the margin law and "
    "a stretch left unread losing what lies beyond the margin; over P steps the counts q c of "
    "windows a c with q c a c <= P total at most P, and P k for readers naming k a step; no "
    "schedule reads three conditions within 2, 3 and M steps, for every M, though for M >= 7 the "
    "counts over 6 M steps total 5 M + 6; two schedules interleaved read within twice their "
    "windows, a binary code reads a condition at depth k within 2^k steps, items with Kraft weights "
    "at most 2^D are all read by one code, and windows with whole weights 2^(D+1) <= q c a c "
    "totalling at most 2^D are read by one schedule and kept. "
    "Continuity: over relata listed without repetition, transfers moving only between relata "
    "adjacent under a Bool relation balance a step exactly where the total is conserved on every "
    "family the relation closes, the transfers routed one relatum at a time; a law reading only a "
    "relatum and those adjacent to it and conserving the total from every configuration conserves "
    "it on every closed family, so its runs balance along the relation; swapping two levels "
    "balances along the full relation and not along the empty one. "
    "Loops: the amount carried by routes of at most j responses rises with j to the carried "
    "amount and is exact up to step j; where no chain of j + 1 couplings ends at a condition, "
    "order j is exact there, and with every condition listed a chain as long as the list passes "
    "a loop, so where no loop lies upstream the order one less than the number of conditions is "
    "exact at every step; where the couplings hold at every step a fed loop upstream leaves every "
    "order inexact, so a finite order is exact from every start exactly where no loop lies "
    "upstream; around a loop what has reached it returns multiplied, every time around, by at "
    "least one plus the product of its strengths; with starting gaps at most D and the strengths "
    "into each condition at most M a step, order j carries at most D times the sum over i <= j "
    "of C(t, i) * M^i, the carried amount at most D * (1 + M)^t, and a cut at order j misses at "
    "most their difference, all three attained by a self-loop; a doubling outgrows every "
    "polynomial, so with the same formations and strengths at every step the carried amount, "
    "and the most difference that can arrive for every law with those strengths, is bounded by "
    "a polynomial exactly where no loop lies upstream. "
    "Remainder: for every schedule of couplings, the carried amount is order j plus what j + 1 "
    "responses in turn carry from it; order j misses something at a condition exactly where a gap "
    "is conveyed there through j + 1 responses, each reading a level the one before had reached, "
    "and is exact from every start exactly where no chain of j + 1 couplings in time order ends "
    "there; a finite order is exact from every start exactly where those chains are bounded; a fed "
    "loop of recurring couplings upstream leaves every order inexact, and where no coupling reads a "
    "level from step N on, order N is exact; where every coupling from step N on recurs, the chains "
    "are bounded exactly where no loop of the couplings from step N on lies upstream, with no "
    "listing of every condition, and without such a loop the carried amount is at most a "
    "polynomial; the results of Loops on exactness follow as instances. "
    "Routes: for every weighting with each step split into a ground and a response part, order "
    "j of the sum over histories is exact at every horizon up to j, readings keeping the laws "
    "can be taken order by order, and for counting the orders rise to the sum; with one "
    "configuration, ground one and response M, order j at horizon n is the order sum of Loops "
    "and the sum (1 + M)^n; with counting weights on routes back in time, each step one "
    "response or an end at a source, the transfer of horizon j + 1 is order j of the carried "
    "amount at every condition and step, so each order and the carried amount are sums over "
    "courses, horizons rise to the carried amount and miss at most the bound on a cut, and with "
    "stationary strengths a finite horizon is exact exactly where no loop lies upstream. "
    "Closing: the couplings formed by step T are those acting before T, every chain is formed "
    "by some step, so the loops are those formed by some step; the loops formed by T + 1 are "
    "those formed by T and those through a coupling acting at T that closes a chain, and an "
    "exchange responding to the level it gives to forms a loop of one; the carried amount up to "
    "T reads only the couplings before T, so with no loop formed by T upstream it is at most a "
    "polynomial up to T; a self-loop forming at T and one forming later agree up to T, one "
    "doubling after; strengths read from the levels so far generate a course that is the "
    "carried amount of the strengths it reads, and in the threshold witness the loop forms at "
    "the step the level reaches the threshold and the level plus one doubles from then on. "
    "Thresholds: a law reading a schedule is coupled to every unread level with strength zero, so "
    "the strengths restricted to what is read are strengths of it, every coupling reads its level, "
    "no loop passes through a level nothing reads, and a loop forms at a step only through a "
    "formation reading there a level downstream of where it gives; laws reading through a "
    "registration read every schedule covering it, and their courses are policies through it; for "
    "every law, courses apart only in an unread stock are alike elsewhere, the gap held; a law "
    "reading a stock only below a threshold, every law reading through a registration with the "
    "stock unobserved among them, carries a raise of it nowhere up to the break, and before the "
    "break gives as its standing law, which does not read the stock and has no loop through it; in "
    "the draw witness every strength couples the stock into itself, and a raise shows only after "
    "the break. "
    "Observation: a gap of one stock alone is conveyed only downstream of it, so the carried amount "
    "is zero elsewhere; a law reading a schedule reads it into every condition, a level unread into "
    "a condition is coupled into it with strength zero, and routes of the restricted strengths are "
    "routes of reading; for every law reading into each condition a schedule of listed levels, two "
    "courses apart at the start only in a stock are alike at every condition and step not downstream "
    "of it by the readings formed by then, so a formation exchanges alike where its readings lie off "
    "the downstream; a route forms by closing; in the measurement witness the route and the loop "
    "through the stock form at the step the measurement starts, and the raise registers in the "
    "record after it. "
    "LevelCoupling: strength zero is exactly no response, and a response of an exchange to one "
    "level is a coupling of every strength array of the law; for a law reading through "
    "registration a level neither depended on nor observed is coupled with strength zero, a "
    "response is a route of reading in every schedule covering registration, a condition depended "
    "on and not observed passes only a crossing of its need, changing the formation's admission "
    "only where its other requirements are met, where that admission is decided a crossing passes "
    "exactly where the condition is required with a positive need, and observing is exactly where a level can couple "
    "into a formation within its need; under a law reading through dependence alone, a formation "
    "exchanging across a step only where the levels there admit it takes and gives no less where "
    "the levels at the step stand no lower, the history before alike, so a response carried by "
    "such formations rises with the levels at the step and falls only where some level there falls; "
    "a response to one level at the step, up to a bound, is carried by such a family exactly where "
    "it rises with that level, by units at thresholds; supplying what a level lacks of a positive "
    "amount passes by level and is carried by no such family; where the level and a complement "
    "stand at a fixed total, units depending on both, one for each level up to the total, carry "
    "every response to the level. "
    "MutualDependence: sharing conditions throughout, mutual dependence (every influence closure, "
    "equivalently every reach closure, the whole) and mutual feeding are each strictly stronger "
    "(Clearing, Drawing), and under each, significance bounded by the matching closure is the "
    "continuation condition; around a loop of couplings holding at every step what reached its "
    "condition at least doubles each turn, there and downstream, and the carried amount stays within "
    "D (1 + M)^t; transmission with carriers leaving at least a and others at most b raises the share "
    "ratio at least as (a/b)^n; under balance a draw exceeding all earlier draws leaves more than half "
    "the stock at every step it is met and needs 2^n - 1 for n steps (DoublingDraw attains it). "
    "Frequency: counting the steps at which anything couples, the carried amount is at most D "
    "times (1 + M) to their number, attained by a self-loop coupling at the steps of any "
    "schedule; every return around a loop at least doubles what reached it, so returns with 2^i "
    "outgrowing every polynomial in their steps run away whatever the strengths, and where 2 to "
    "the count is polynomial so is the carried amount; a self-loop is polynomial exactly where 2 "
    "to its count is; the sparse self-loop at 0, 1, 3, 7, ... recurs, leaves every finite order "
    "inexact and stays polynomial; a coupling that stops does not recur, and where each recurs or "
    "stops the schedule settles; every schedule settles exactly where every decided two-place "
    "family has every row true somewhere or some row false throughout, which gives LPO, and the "
    "self-loops coupling once at the first true step of a decided sequence all settle only under "
    "LPO; the loops of Loops and Closing are instances. Strengths read off what has passed through each "
    "coupling read the levels before, and what passes is what the formed course carries through it; "
    "where they are zero once A has passed and A has passed by N, the coupling stops by N, nothing more "
    "passes, what passes in all is below A and the most one step passes, and with every coupling so "
    "saturated a finite order is exact; acting at each step until saturated from a standing level it "
    "stops by step A; with strengths f(a) times a coupling acting at each step, f not rising, it stops "
    "exactly where f reaches zero, and floored at one it recurs and, coupled into itself, leaves every "
    "finite order inexact. "
    "Repeated disturbance adds what the later couplings multiply, the undisturbed rate its case. "
    "Tail: a number read off levels that no single condition changes is one that levels agreeing "
    "from some condition on give alike, and the law exchanging it reads what has stood, is "
    "insensitive to every condition and, where the number differs, does not read through what it "
    "is sensitive to and has no least registration; the tail law of Sensitivity is the instance "
    "of the indicator of vanishing; with the conditions numbered, such a number, a law "
    "insensitive at a step to every condition that still differs there, and a counterexample to "
    "the least registration each exist exactly where a rule decides of every Boolean sequence "
    "whether it is false throughout, the law of levels that never vanish being built from the "
    "rule; the decision of vanishing is exactly a rule deciding whether a sequence has a true, "
    "which gives that rule and LPO. "
    "Onward: within finitely many configurations a run starts at a configuration exactly where a "
    "course as long as the list does, exactly where courses of every length do and exactly where "
    "a course leads to a return, with no decision and no selection, and whether one starts is "
    "decided where the successors are listed; a run starts at each member of a family that keeps "
    "moving and stays in it; merging nothing, a configuration returns exactly where a course as "
    "long as the list starts there, nothing rises within a family that keeps moving, and a "
    "configuration with courses of every length that never returns needs openness; a test "
    "recognizing among enumerated moves a step that stays in the family gives a run by search; "
    "asked of every process, a run from every member of every family that keeps moving is exactly "
    "dependent choice. "
    "Runs: a world is a run by its type and exactly a run of the law its webs and exchanges show, with "
    "its history's configurations and moves, and every run on webs "
    "and exchanges is a world; a world balances exactly where it is a run of the law of exchange on "
    "webs, and with the rest counted every world is such a run; a law of exchange's course is a "
    "world, balanced exactly where the law is feasible, its process is the one run of a "
    "determined law, and the carried amount is the standing of a balanced world. "
    "CourseWorlds: the gap between the worlds of two acts under one law is at most the carried "
    "amount, attained, so the act worlds bound the difference exactly as every two balanced flows "
    "do, and the laws of Loops, Remainder, Routes, Closing, Frequency, Thresholds and Observation "
    "hold of those worlds. "
    "LearnableRuns: a run of a determined law is its orbit, runs beginning alike in the frame of a "
    "registration give every learner the same record, and in a world a list holds a target is "
    "learnable along every run exactly where runs beginning alike have targets that agree from "
    "some step on; learning through a map is tracking in the limit, and where the target is "
    "invariant along the law identification in the limit, which it is not without that premise. "
    "Unrolling: given nothing, a prefix fixes the whole future through the map in every world a list "
    "holds: unrolled on its own proposals, the extrapolation by elimination over the lasso candidates "
    "proposes the value through the map at every step ahead from the identification bound on; a "
    "feature is learnable exactly where it is, from some step on, a reading of that future, and given "
    "nothing no extrapolation learns every learnable feature. "
    "Labels: in a world a list of N holds, a feature is learnable through the map exactly where the "
    "extrapolation given some table of at most N labelled names of N - 1 values learns it, the table "
    "of the world being one; every value the feature takes once that extrapolation rests is a label; "
    "where the map also carries the feature, the extrapolation given nothing learns it and the labels "
    "before the bound fix every later one. "
    "ParityReadings: the registrations glue at a step of a run exactly where the world of readings "
    "is context-free there; for a parity system a respecting world of readings is context-free at "
    "a step, and a frame of context-free claims fits, exactly where no selection of contexts "
    "contradicts; quantum registrations of the square exist, leave the world of readings "
    "context-free at no step and fit no frame of context-free claims. "
    "FinerTraces: the finer courses of n steps are exactly the finer law's traces of n steps taking "
    "listed moves to listed configurations; the law of steps of positive weight is the finer law "
    "with the situation forgotten, and situations exist exactly where it has a course. "
    "HistorySums: where a weighting vanishes off the steps a possibility admits and what is read "
    "vanishes off the possibility's reading, the sum over histories vanishes wherever possibility "
    "does not reach the reading; the transfer over n + m steps is m steps of the transfer over n, "
    "and the weight along a joined course is read at the joint; the exact order i reads order i "
    "through each step's ground part and order i - 1 through its response part, vanishes above "
    "the horizon and is taken order by order by a reading that keeps the laws; where alternatives "
    "commute it is the sum over the courses with exactly i responses, taking each step through "
    "one part loses nothing, the orders of Routes are its partial sums and the whole sum is the "
    "sum of all of them; for one configuration with ground one and response M the exact order i "
    "is binom n i * M^i; with the first possible course in listed order, whose alternatives do "
    "not commute, one step's sum is not the sum of its exact orders; two weightings that vanish "
    "off a possibility's steps and agree on each step between a configuration and the reading "
    "have the same transfer; read on a process whose steps the weights read, these are laws of "
    "its traces: no weight where no trace reaches, traces split at every number of moves, an exact "
    "order not zero has a trace and a course of the parts with exactly that many responses, and "
    "the steps between are those on a trace from the start to the reading. "
    "FormedLoops: up to a step, a world whose strengths are read off its own standing stands as "
    "the balanced world its couplings formed before that step carry; the onset, threshold and "
    "schedule witnesses of Closing and Frequency are balanced worlds, the threshold world's loop "
    "of the couplings it reads off its own standing forming at the threshold and not before. "
    "AttractionRuns: attraction on the process of a determined law: what every run is drawn into. "
    "Boundaries, section BoundaryFlows: the self's boundaries drawn along what a flow relates. "
    "Boundaries, section BoundaryWorlds: the presupposition along what affects what in a world. "
    "Courses, section CandidateRuns: cross-situational resolution step by step along a run. "
    "Capture, section CaptureWorlds: a target's share among descendants. "
    "Listing, section CensusWebs: counts of arising and ceasing where they exist, and listing once. "
    "ContactCourses: revision rules as processes, and encodings along a run of channels. "
    "ContextualRuns: the parity bounds and the parts of no whole along the runs of any process. "
    "ContinuingRuns: the witness of continuing revision at yield nine, read along its run. "
    "CopyCourses: the laws of copying on the courses and runs of its processes. "
    "Countdown, section CountdownCourses: countdown on the courses of a partial law's process. "
    "CounterfactualRuns: the course of an act on runs of the standard model and on the course world. "
    "CouplingTraces: couplings read as the steps of a process. "
    "CourseRoles: one course, one kind or two roles. "
    "Units, section DependenceWebs: support in a fixed unit, and coextinction with no reserve. "
    "Diagonal, section DiagonalRuns: completing a registration within what it registers, as a process. "
    "Sampling, section ExchangeFlows: uniform descent, and what a sampled flow keeps of an absent relatum. "
    "HorizonWebs: the horizon in the support-gated law, on its webs. "
    "IdentificationRuns: the states of a run and what a bounded record fixes. "
    "The same course through the map is the coarsest relation keeping a map's values that a determined law keeps; a class keeping the values and carrying the law is coarser than every such relation exactly where it merges exactly the configurations with the same course, and, where a list holds every configuration, coarsest among such classes into the universe of the values exactly there. Where a reading gives the values of what couples into a formation, being alike through its couplings up to a step is one prefix of its own course, a selection through them selects by that prefix, and own courses with at most N and N' states fix what it tells apart within N + N' - 1 steps, a bound attained. "
    "Composition, section JointPlanFrames: joint plans of joint frames: nested decompositions read through a description. "
    "LastingRuns: lasting and reaching on runs and courses. "
    "LearningRuns: what a run's registered record fixes and what a learner reaching it does. "
    "Entropy, section LevelWebs: laws of a condition's level and a family's configuration on a web. "
    "Likeness, section ListedOutcomeFrames: what fixes likeness where each move has listed outcomes. "
    "ListedWebs: the laws of listing what is active, read of a web's activity. "
    "MoveFormation, section MoveRuns: where the moves of a run are formed. "
    "OrderNormal, section OrderWorlds: the arrangements of a world's exchanges, and its readings in time. "
    "OneStep, section PassageWorlds: what the stated laws of one step and the following of passages give of worlds. "
    "Branching, section RecurrenceRuns: recurrence on the process of a determined law: merging, returning and the kept history. "
    "Courses, section ReducedRuns: what a reduction keeps of the courses and runs of a law. "
    "ReferencePlanTraces: revision of a reference plan as a process of the spine. "
    "Courses, section RetrodictionRuns: reading an earlier configuration of a run from later dated records. "
    "Revision, section RevisionRuns: what the history of a run's registrations selects, and the reconstruction steps. "
    "RouteTraces: the orders of a sum over a process's histories. "
    "SeekingRuns: the boundary of enough on the unfolding. "
    "Enough: under an undetermined law some run comes to rest with its target met exactly where a "
    "reachable configuration stays and meets it, and every run does exactly where every reachable "
    "configuration with a step that stays meets it and every run settles; under a determined law the "
    "two are one. "
    "Settling: in a world a list holds, some run keeps changing exactly where a reachable change can "
    "be undone; not changing for ever is not settling, which is the limited principle of omniscience "
    "already for two configurations. "
    "LastChange: along a run a list of N holds, with no change within a loop, there are fewer than N "
    "changes, and with decidable configurations the run is not not settled; settling every run from a "
    "configuration with no reachable change that can be undone, for every process of decidable "
    "configurations in a world a list holds, is exactly the limited principle of omniscience, and "
    "with it assured enough is every reachable stay meeting the target and no reachable change "
    "undoable; a law's run with a quantity that never falls along it, rises at every change and stays "
    "at most d above its start is still from some step at most d, with no omniscience; a run still "
    "from two steps is at one configuration at both. "
    "LimitVerification: a reading verified in the limit by a method fixed by the record is a union of "
    "closed readings, one refuted in the limit a meet of verifiable ones, readings of tests both; with "
    "decidable configurations settling is verified in the limit, and on the free process it is dense "
    "with a dense complement, neither verifiable nor refutable, and under Markov's principle refuted "
    "in the limit by no method; recurrence is refuted in the limit and under Markov's principle "
    "verified in the limit by none; identification in the limit decides each hypothesis in the limit; "
    "saying from not recurring where a run stops, or which of two recurring guesses recurs, is the "
    "limited principle of omniscience. "
    "SelectionRuns: a selection through a run's registered course. "
    "SensitivityWebs: sensitivity on webs and flows: what depends on the whole, read off the courses. "
    "SituationTraces: the counts of situations are counts of the traces of one determined process. "
    "Stock, section StockTraces: when a course is executable on a stock, in closed form. "
    "StrengthFlows: coupling strengths read off the flows a law gives. "
    "Tail, section TailRuns: the omniscience a law of the whole takes, stated of every run. "
    "Counting, section TallyWorlds: the counts a world's census can have. "
    "TypicalRuns: what counting says of the records of runs of free branching. "
    "WeightedTraces: integrating out and memory, on the traces of processes. "
    "Selection: two histories are selected alike by every selection through a selector's registration "
    "exactly when the selector registers them alike, and likewise for pooled registration; with the "
    "rest fixed, selection and scoring are blind beyond the registration closure; the clearer's "
    "selection misses the dweller's ending, which the dweller's and the pooled registration select; a "
    "flow reaching beyond the registration closure to raise a gauged store is selected, alike with "
    "raising it without reaching beyond; selection supplying the carriers, their share rises among "
    "descendants. "
    "SelectionGap: where the rest follows a law of exchange reading through coupling and an act "
    "differs only beyond the actor's coupling closure, every selection through a member of the "
    "closure selects the flows with and without the act alike, the response derived from the law; "
    "with both acts laws, the two generated courses are selected alike. "
    "SelectionReach: in a balanced flow, where a family containing what couples in gains nothing "
    "across a step, a rise of what couples in has a formation giving it more than it takes from it "
    "and taking from beyond it, with equality decided from a condition no member of the group "
    "couples into, the rise paid from beyond in full; so a selection holding only where what "
    "couples in rises holds only on flows "
    "reaching beyond the coupling; Diversion is an instance, and its supplying flow shows the "
    "premise binds; graded by the containing family's inflow, where the family rises by more than "
    "that inflow a formation raising it takes from beyond, the rise past the inflow is drawn from "
    "beyond in full and a selection rewarding such a rise favours reaching beyond, the supplying "
    "flow rising by exactly its inflow. "
    "DrawnBeyond: in a balanced flow, where the family with the conditions beyond it gains nothing "
    "across a step, the family's stock and the beyond's after the step with what the whole loses are "
    "the two before, the beyond falling by at least the rise and under dissipation by one unit more "
    "for each taker; where the rise with the loss exceeds the slack of dependences beyond met at the "
    "step one of them is broken, found by deciding each, conditions on which nothing depends "
    "counting in full beside the slack, and where activity needs support its "
    "formation is not active after the step with that dependence as strong; a selection holding "
    "only where the family rises above that slack holds only where a formation outside the group "
    "loses a dependence on a condition no member couples into; a formation raising the family from "
    "nothing new takes from beyond, so over generations whose more offspring go only to raisers the "
    "share reaching beyond has no discordant pair, does not fall where each offspring of a reaching "
    "member reaches, and with exact transmission moves only upward; over a stretch at every step of "
    "which the whole gains nothing the family rises by at most what the beyond loses, so a rise above "
    "all the whole held needs a step that gains; Diversion breaks the dweller's dependence and ends "
    "it, a slack equal to the rise breaks nothing, the share rises from a half to the whole in "
    "Spreading and falls where reaching is not carried on; graded by the whole's inflow, the "
    "beyond falls by at least the rise less the inflow, a rise above the slack and the inflow "
    "breaks a dependence beyond and a selection rewarding it favours the break, a formation "
    "raising the family by more than it adds to the whole takes from beyond, and over a stretch the "
    "family rises by at most what the beyond lost and the stretch's inflow. "
    "ExcessElsewhere: in a balanced flow whose whole gains nothing over a stretch, with one bearer "
    "depending on the conditions beyond a family at needs met at the start, the family's stock above "
    "its start with the slack beyond brings a condition beyond below the bearer's need, and where "
    "activity needs support the bearer is not active; so an active bearer keeps a condition at most "
    "at its start with the slack, the cap of a band derived. "
    "JointDraw: in a balanced flow a dependence met at a step breaks across it exactly where its need "
    "with all that the formations take exceeds the level with all that they give; on one condition the "
    "highest needs break first, whoever takes; where only active formations take what they draw on, "
    "every break lies on a condition an active formation draws, the dependence beyond broken by a rise "
    "above the slack among them; a break where each drawer's own take is within the slack has every "
    "drawer taking strictly less than all that is taken; restraint by the excess, by any drawers, keeps "
    "the need met; over a run, taking no more and giving no less from levels as high holds every "
    "condition as high and eases the course, so under the whole-run reading a restrained course "
    "extends an overdrawing one exactly when it includes an event the other withholds, for any number "
    "of drawers, and every comparison satisfying C ranks it higher; under the stepwise reading the "
    "same holds where moreover the restrained flow takes from no condition more than it gives, and "
    "under the relation-level reading where the restrained course also takes part wherever the other "
    "does; "
    "TwoDrawers: each take within the "
    "slack, the joint draw breaks the third formation's dependence and it ends, one drawer restrained "
    "keeps it, and under the whole-run reading every comparison satisfying C ranks the restrained course higher. "
    "Optimum: over any set of outcomes every order rising with the levels of a family, ranking above "
    "every outcome that exceeds another on the family whatever either holds beyond, has its optima at "
    "the least level beyond, condition by condition, exactly where every eligible outcome standing "
    "above another at a condition beyond is not unbeaten on the family; with room, or with shared "
    "units moving a unit beyond into the family, every optimum is there, and an order ranking above "
    "wherever a rising order does is rising; where the levels after a step are such an optimum and "
    "each condition beyond is depended on at a need it meets, a dependence beyond is broken exactly "
    "where some eligible outcome leaves its condition below the need, and where activity needs "
    "support with the dependence as it was its formation is not active after the step, no member of "
    "a group coupled only into the family and coupled into by none; of two balanced steps from equal "
    "totals gaining nothing on the whole one leaves the family at most where the other does exactly "
    "where it leaves the beyond with the loss at least where the other does; restricted to outcomes "
    "keeping each dependence beyond, with room among them and each need attained, the optimum breaks "
    "nothing and the family rises with the loss by exactly the slack; the optima of all orders "
    "rising with a family are, together, the eligible outcomes unexceeded on it, so every optimum "
    "of every such order lacks a property exactly where every such outcome does, and with room, "
    "where the property bounds a condition beyond below by B and some eligible outcome stands "
    "there below B, no optimum has it, exactly so over every eligible set with room; Drain: the store's optimum "
    "drains the source and the dweller ends, counting the source after the store drains it, without "
    "room keeping is an optimum, a satisficing order has both the keeping and the draining outcome "
    "among its optima, and the keeping optimum takes the slack; read off one step of exchange, the "
    "outcomes open to a part are the levels after every balanced step in which the rest exchanges "
    "as it does and each member takes from each condition at most its capacity, gives only to a "
    "listed family and gives it no more than it takes from it; among them, above any floors, an "
    "outcome above another at a condition beyond is exceeded on the family, with no premise beyond "
    "listings without repetition; above its floor an optimum of every order rising with the family "
    "has each member take its whole capacity at a condition beyond and give nothing there, so it "
    "stands at its floor or at the level before with what the rest gives, less what the rest takes "
    "and less the capacity; with no floor, at that or at nothing; "
    "each of these holds wherever the order ranks above the optimum the outcome with one unit "
    "moved from that condition into the family, as every rising order does; where no member may take from a "
    "condition beyond every optimum leaves it where the rest leaves it, and lowers it below that "
    "exactly where the part has some capacity and the rest leaves something there; on a web a "
    "dependence beyond is broken exactly where its need exceeds what the rest leaves less the "
    "capacity; Drain: a taker of capacity k up to two drains the source to two less k at the "
    "store's optimum, and the dweller's dependence breaks exactly where k is positive; several "
    "formations each optimizing alone, by its own order rising with its own family, at a mutual best "
    "response, each step an optimum among the outcomes open to it with the others exchanging as they "
    "do, leave a condition beyond every family at the level before with what the formations outside "
    "every optimizer give, less what they take and less the optimizers' joint capacity, or at "
    "nothing; where something stands there each optimizer takes its whole capacity and gives nothing, "
    "the optimizers leave it where every optimum of one part made of all of them would, it is lowered "
    "exactly where they have capacity and something is left, and on a web a dependence on it breaks "
    "exactly where its need exceeds that level; TwoTakers: two takers of capacity one at a source of "
    "two leave nothing at their mutual best response, and one taker's restraint is none; over a "
    "course in which a part re-optimizes at every step, each step's level beyond is the level "
    "before with what the rest gives, less what the rest takes and the part's capacity (with "
    "several optimizers at mutual best responses, their joint capacity), and against a renewal "
    "of r a step at a positive need m, at most r below it, a draw k loses a dependence at m "
    "exactly where r < k: above the renewal the level never rises and is below m once the steps "
    "exceed its starting excess, for good; within it the level never falls; what a course draws "
    "is at most the start with r a step; where the renewal stops below m a positive draw is "
    "bounded exactly where r < k and over a long enough course keeping draws more, and where at "
    "least one is given at every step the draw has no bound; a re-reading from a step T on, "
    "keeping the need where met, keeps it at every step exactly where it is met at T, that is "
    "where m + T (k - r) <= the start, and where nothing is given below m a level below it stays "
    "below whatever is drawn; Renewing: a taker re-optimizing its store loses the dweller exactly "
    "where r < k and holds less than a taker of capacity r, and two takers of capacity one at "
    "mutual best responses lose a source renewed by one that either alone keeps, holding less "
    "than the course in which one restrains, none of whose steps is a mutual best response; "
    "ranked as whole courses over a horizon, what a course draws, what it leaves and everything "
    "the renewal falls short of r add to the start with r a step, so balanced courses from one "
    "level are ranked by what is taken exactly as by what they forgo and leave, and two given "
    "alike and ending alike take the same; against a renewal R of the level, at most r, a course "
    "draws across n + 1 steps at most the start with what is given there and r a step after, "
    "exactly where it stands where R gives r at every step to the n-th and leaves nothing; where "
    "such a level is within reach and the capacity, over at least two steps, every optimum of "
    "every order rising with the draw is such a course, breaking at the first step a dependence "
    "whose need lies above every such level and keeping to the horizon one they all meet; "
    "Holding: under the logistic law s (2 - s) from the dweller's need the optimum holds the "
    "source at one and breaks the dweller, and under a gate holding at the need and below it "
    "are both optima, taking the same; valuing what is left after the horizon alike with what is "
    "drawn, a course draws across n + 1 steps with what it leaves at most the start with what is "
    "given there and r a step after, exactly where R gives r at every step to the n-th, whatever "
    "it leaves; where such a level y is within reach and the capacity covers the first step's "
    "draw down to y and r, over any horizon, every optimum of every order rising with what is "
    "drawn and left stands where R gives r at every step to the n-th, the optima of the order by "
    "what is drawn and left are exactly the open courses doing so, the course holding y and "
    "leaving it is one, and over at least two steps with a capacity covering y with r so is the "
    "course leaving nothing; where y is positive the course leaving it is no optimum of the "
    "order by the draw alone; under every such optimum a dependence every such level meets is "
    "kept to the horizon and one whose need lies above every such level is broken at the first "
    "step; Holding: under the gate from the dweller's need with capacity three the course keeping "
    "the source at two through and past the horizon is an optimum and keeps the dweller at every "
    "step, draining it at the end is one too, and keeping is no optimum by the draw alone; under "
    "the logistic law every such optimum breaks the dweller at the first step; with v of at least "
    "one for each unit left, where no open course leaves after n + 1 steps more than y + r, a "
    "course draws with v times what it leaves at most the start with what is given there, r a "
    "step after and v - 1 times y + r, the course holding y and regrowing to y + r at the last "
    "step reaching it and being an optimum; where v > 1, exactly where it stands where R gives r "
    "at every step to the n-th and leaves y + r, so every optimum of every order rising with it "
    "does so and breaks at the first step a dependence above every such level, restoring it only "
    "at the end; at every such v, a worth adding at most w to a course keeping a need m, at or "
    "above which R gives at most q, leaves only optima falling below m within the horizon where "
    "w + q n < r n; Holding: under the logistic law from the dweller's need, the course drawing "
    "the source to one and regrowing it to two at the last step is an optimum at every v, the "
    "only kind above one, and every coupling below n + 1 is outweighed at every v; kept at a need m "
    "through the horizon, where R gives at "
    "most q at or above m, a course draws with what it leaves at most the start with what is "
    "given there and q a step after, and every optimum among the keeping courses of every order "
    "rising with the draw holds where q is given and leaves exactly m, the course holding such a "
    "level being one; so keeping forgoes (r - q) n + m, an order adding to a keeping course a "
    "coupling w with w + q n + e < r n + m, e the end the capacity reaches at or below the level "
    "of greatest renewal, has only optima falling below m within the horizon, one adding w with "
    "r n + e < w + q n and nothing to a course below m only optima keeping it, e between m and "
    "the level holding q, and for a worth adding exactly w both have optima; where q < r every "
    "coupling w with w + e < n + m is outweighed; the courses attaining these bounds draw "
    "nothing after the horizon; Holding: under the logistic law keeping the dweller through "
    "n + 2 steps forgoes n + 3; a course standing at m or above at every step to the j-th, "
    "j <= n, draws across n + 1 steps, with r for each of those steps, at most the start with "
    "what is given there, r a step and q for each of those steps; for a worth adding c for "
    "each step met, every optimum of every order rising with it keeps m through the horizon "
    "where r <= q + c and c exceeds the end e the keeping course reaches, m <= e; meets m at "
    "every step to the n-th where r < q + c; falls below m within the horizon where c + e < m, "
    "e the end the capacity reaches, and so at the last step alone where also r < q + c and "
    "c < m; and where q + c < r and c + e < n + m it breaks the dependence within the horizon; "
    "the course keeping m, the course keeping it to the last step and ending at nothing, and "
    "the course holding the greatest renewal are optima under r <= q + c with m < c, under "
    "r <= q + c with c <= m, and under q + c <= r with c <= m; Holding: under the logistic law "
    "a coupling of three a step keeps the dweller at every horizon, two a step to the last "
    "step, and at most one a step breaks it; counting every step from the first to the last at "
    "which a course stands at m or above, wherever, each such step forgoes at least r - q, the "
    "count from the start its case, so a course below m at some step is worth at most the "
    "keeping course ending at e where r <= q + c, r + e <= q + c + m and e <= c, every optimum "
    "keeps m through the horizon where r + e < q + c + m and e < c, and the keeping course "
    "ending at m is an optimum where r <= q + c and m <= c; Holding: under a burst renewing "
    "four at one, from the dweller's need with capacity three, a coupling of four a step keeps "
    "the dweller under every optimum counting from the start, while counting every step met the "
    "course falling once and met again is an optimum beside the course keeping it, and five a "
    "step keeps it; with the draw of the step from t weighted by w t, "
    "any weighting, what a course could draw at a step with what it drew before changes from "
    "one step to the next by w (t + 1) on the level left with its renewal against w t on it "
    "held; against an open course from the start leaving nothing whose level gains the most "
    "at each step to the n-th, no course draws more, weighted, across n + 1 steps, every "
    "optimum of every order rising with the weighted draw gains at each step what that "
    "course's level gains and leaves nothing weighted at the end, and that course is an "
    "optimum; every optimum stands below a need above which every level gains less, breaking "
    "at the first step a dependence needing it; where w (t + 1) (z + R z) < w t z for every "
    "positive z, with a capacity covering the start with its renewal, every optimum stands at "
    "nothing at every step to the n-th, and with <= the course doing so is an optimum; where "
    "R 0 = 0 and some y within reach has w t y < w (t + 1) (y + R y) at each step, with a "
    "capacity drawing down to y and holding it, no optimum stands at nothing at the first "
    "step; Holding: under the logistic law with weights falling more than twofold a step the "
    "source is ended at once and the dweller broken, at exactly twofold ending and holding at "
    "one are both optima, and falling less than twofold every optimum holds it at one and "
    "breaks the dweller; a course whose weighted gain at each step to the n-th is at least that "
    "of the level of any open course, open and leaving nothing, is an optimum and every optimum "
    "gains what it does, the course of greatest weighted gain the case; from s at most y, where "
    "z + R z rises with z below y, the course rising as fast as what is given allows up to y "
    "stands at each step at or above every open course or at y; where the weighted gain rises "
    "with the level up to y and is greatest at y, with a capacity covering y with its renewal "
    "and R 0, that course leaving nothing is an optimum; where the gain rises strictly below "
    "y, every optimum stands at its level and draws nothing before it at every step to the "
    "n-th where it is below y, restoring within those steps every dependence whose need that "
    "level meets; where y gains more than every other level, every optimum stands at y where "
    "the rising course does; Holding: a source doubling up to eight, from one, with weights "
    "falling less than twofold a step is rebuilt to two, four and eight by every optimum and "
    "the dweller restored at the first step, at twofold ending at once is an optimum too, and "
    "falling more than twofold every optimum ends it; each of these laws holds over any law G of "
    "what stands, a level z at the step from t giving G t z to be drawn or left, with holding or "
    "rising to y needing y <= G t y, the renewal law G t z = z + R z the case from which the "
    "laws above are stated; where at each step to the n-th G (t + 1) z <= z and the weighting "
    "falls at every step, or G (t + 1) z < z for z > 0 and the weighting is positive and rises "
    "at no step, with a capacity covering G 0 s and G t 0, every optimum stands at nothing at "
    "every step from the first to the n-th; where others first leave K t z of the level z and "
    "that renews by R, G t z = K t z + R (K t z), and every dependence on the base with a "
    "positive need met at the start is broken at the first step; Holding: from two, a source "
    "doubling up to eight is rebuilt to four and eight by every optimum alone under weights "
    "falling less than twofold a step, ended at once with others leaving a quarter, ended under "
    "weights falling at every step with others leaving half, and with equal weights and others "
    "leaving half ending and holding at two are both optima; with k drawers in turn at each step, "
    "drawer d leaving of what it is given a at least its floor low d t a and at most a, what the "
    "last leaves standing at the next step as G t of it, each ranking what it draws over the "
    "steps that remain, a profile revising another where each of its rules is a best response "
    "against the other at every step from every level and perfect where it revises itself: what "
    "a best response keeps above its floor returns to it at least one for one, so a drawer leaves "
    "its floor wherever what it draws later does not depend on what it leaves, every drawer at "
    "the last step; where two drawers u < v have no floor, whatever the others' floors, through a "
    "drawer leaving nothing nothing passes, along every sequence of revisions from round p c on (p "
    "three, or two where u is the first) every drawer leaves its floor at the last c steps, a "
    "revision always exists, every perfect profile is the floor profile and the floor profile is "
    "perfect, and where a drawer leaves nothing the base stands at G t 0 and a dependence above "
    "G 0 0 met at the start is broken at "
    "the first step; Holding: under the gate, alone an optimum keeps the dweller, restraint keeps "
    "it, every perfect profile and every profile revised from restraint from round 2 (n + 2) on "
    "breaks it; under doubling over two steps with the second taking at most one unit every perfect "
    "profile has the first leave everything from three, keeping the dweller; AtOnce: drawers drawing "
    "at once from portions of the level, what all leave standing next as G t of it, where each "
    "portion returns what its drawer leaves less than one for one: revision from any profile draws "
    "everything at the last c steps from round c on, drawing everything is perfect, every perfect "
    "profile draws everything, and a dependence above G 0 0 met at the start is broken at the first "
    "step; drawers in turn ranking position, k times their draw against what all draw: at the last "
    "step every best response draws everything; where G t 0 is at most G t x and there are at least "
    "two drawers every profile perfect for position draws everything at every step, drawing "
    "everything is perfect and the base stands at G t 0, a dependence above G 0 0 met at the start broken at the first step; with one drawer every profile is perfect, "
    "and in Stopping, where anything left stops what stands next, drawing everything is not perfect "
    "and every perfect profile has the second drawer keep the unit it is given at the first step. "
    "AtOnce: drawing everything is perfect exactly where no portion returns more than one for one on "
    "what its drawer alone leaves, the others drawing everything; where each returns less, a portion "
    "never rises with what is left and no profile draws any drawer more than drawing everything; a "
    "profile holding the level and drawing each drawer more at every later step than the drained base "
    "gives draws it more over a horizon longer than its first portion; a perfect profile draws "
    "everything at the last step; for a drawer given the whole drawing everything is not perfect where the whole returns "
    "more than one for one; under halves, drawing everything is perfect for two and breaks the "
    "dweller, holding at six keeps it and draws each more, and for the whole drawing everything is not perfect. "
    "OptimumSeason: LA4's test season as season.py runs it has three independent parts, the ground's "
    "catch, the bay's fish and the landings; the ground's best catch is 34; with shared units every "
    "optimum of every order rising with the catch empties the bay; the landing site, and the bay ranked "
    "by the ground's catch alone, give no room, and the orders by the catch alone and by the ground's "
    "have optima keeping and ending; over seasons with natural weights the bay left is at most 40 times "
    "one less the nearness. "
    "CoupledDrawers: with c in each drawer's worth for each step a positive need m is met, two drawers or more "
    "in turn with no floor leave nothing at every step before the horizon where c < m, whatever the "
    "renewal, and under the gate keep exactly the need where m < c; on the gated renewal with c < m "
    "and 0 < c + q one drawer keeps the need at the first of two steps where several in turn drain; drawing at once the drain is perfect exactly where no drawer alone "
    "gains more than it leaves, and at every c where no portion reaches the need and none returns "
    "more than one for one. "
    "LawAlongRun: under an equivalence, some process going alike under it admits a run's steps "
    "before a step exactly where two of them alike under it, by the same move, end alike, the record "
    "read under it being the witness and once failed failing from then on; through equal "
    "projections the record is the least candidate and through the identity at every step this is "
    "the history law; with dependences read off the configuration, what a formation couples into at "
    "each occasion is such an equivalence, fixed conditions being the instance that matches "
    "Web.AlikeThrough and unchanged dependences giving one criterion; a run can be consistent where "
    "the process does not go alike; the image is an exact finite-path projection exactly where "
    "configurations alike match each other's steps, which going alike does not give; in Unseen "
    "coupling into an uncoupled level restores the law, and in Changing a dissolving dependence "
    "carries a law a forming one breaks. "
    "SetPointOptimum: an order nearing a set point of the family ranks above every outcome lying, at "
    "each condition, between the set point and the other and nearer at one; where the family holds a "
    "condition no asymmetric such order is rising; where an eligible outcome reaches the set point "
    "every optimum stands at it, and the optima of the class are exactly the eligible outcomes at the "
    "set point; below the set point the order rises and the drain of Optimum returns, in an exchange "
    "by the whole capacity; in a balanced step in which the whole gains nothing the beyond falls by the "
    "family's shortfall from its set point with the loss, a dependence on one condition beyond breaking "
    "exactly where that exceeds its slack; a term counted after the set point leaves the most beyond in "
    "total that any way of reaching it leaves, and counting less drains; formations holding their "
    "families' stocks take at least their loss and end a gated condition jointly, no order or choice "
    "entering. "
    "SampledSelection: a selection through a formation's couplings on a web read at strictly increasing "
    "times, taken back along the reading, is a selection through its couplings on the web; the coupling "
    "closure read at the coarser steps lies within the coupling closure and, the reading from step 0, "
    "equals it where every dependence is a dependence at some step read; with each relatum listed once the "
    "levels without a part read at the coarser steps are the levels without it of the flow read there, so "
    "every selection through the couplings read there, of a formation within the closure read there, "
    "selects the sampled levels with and without a part beyond that closure alike; in a built case, of a "
    "part within the closure and beyond the closure read at the even steps, the levels with and without it "
    "are separated by a selection through the selector's couplings and by none read at the even steps. "
    "SelectionPool: a pool's coupling closure is the union of its members'; with the rest fixed, "
    "every selection through the pooled coupling of a group within it selects a part beyond it "
    "alike (both in Selection, whose single formation's law is their case); some pooled selection separates two histories exactly when the members do not all "
    "couple them alike, and, with the members listed and each member's coupling decided, exactly "
    "when some member couples them apart; where the rest follows a law of exchange reading "
    "through coupling and a pool's act differs only beyond its coupling closure, every selection "
    "through the pooled coupling of a group within the closure selects the flows with and without "
    "the act alike, while a formation whose admission the act changes separates them through every "
    "pool holding it; a formation coupled by level into everything another couples into selects "
    "through at least the pooled coupling of the two, and its coupling closure is the pool's where "
    "the other exchanges with a condition coupled into it, so with the rest fixed, or following a "
    "law reading through its coupling, it selects alike what lies beyond the pool's closure; every "
    "selection through another's couplings is one through a formation's own exactly when whatever it "
    "couples alike the other does, and then the other's acts under a law reading through its coupling "
    "are fixed by what the formation couples into; in "
    "Clearing, pooling with the dweller closes the clearer's gap, reading the clearer's couplings "
    "does not and reading the dweller's does. "
    "A pool read by its majority separates by shares: a distinction held by fewer than half is outvoted. "
    "PoolResponse: where a law of exchange reads through the coupling of each formation outside "
    "a part, a selection through the acts of a group outside it is a selection through its pooled "
    "coupling, and what the acts separate some member couples apart, the members listed and "
    "decided; with the coupling classes decided the bound is exact, and the law exchanging nothing "
    "shows that coupling does not fix response; under the conditions of the gap for a pool's act, "
    "nothing within the pool's coupling closure outside the acting part responds to the act; a "
    "pool meets a part's responsive reach exactly where the part meets its closure, a pool beyond "
    "the reach does not respond, and no member responds before a difference enters what it "
    "couples into; in Clearing what a pool separates goes unresponded outside the clearer's part, "
    "and in Loop a response returns through the actor's coupling closure. "
    "PoolCourse: a member that has coupled two histories apart keeps the pool apart while it stays; "
    "a pool admitting its next members through its own pooled coupling has the same members under "
    "two histories up to the first step it couples them apart, separates them there along either, "
    "and never separates them exactly when the pool along the other never does, every selection "
    "through it then selecting them alike; an admission by what no member couples into separates "
    "a loss the self-recruiting pool never does. "
    "Training: two laws of what has stood exchanging alike along the levels the first generates "
    "generate the same levels; candidates giving alike along the course the first generates in each "
    "situation, a situation fixing the others' law, the start and the execution, have the same courses and "
    "are trained alike by every training reading candidates through their courses, and an explored law is "
    "fixed only at the steps left to it; within the laws reading through a lumping of histories, two with "
    "the same courses exchange alike at every history it lumps with a course, and at a history it lumps "
    "with no course a law of the class with the same courses takes any amount, responding there or not, "
    "the coupling and agreement being lumpings; a training through a reward's couplings trains two "
    "candidates alike exactly where their levels are alike through them, the optimum of a reward through "
    "them is one, with the classes decided some such reward settles on one of two candidates apart "
    "through them, and candidates agreeing on what couples into the reward's closure are trained alike; "
    "every settled candidate is a rest of every improving search, which under a reward at most B rests by "
    "step B + 1; a local search rests exactly where no neighbour is rewarded more, and with every candidate "
    "a neighbour exactly where the reward settles; a reading the same for every candidate leaves the "
    "optimum at any weight, as a reading after the rest's end does where the rest outruns a gated renewal "
    "in every candidate's course; in the computed commons restraint is settled exactly at weights of at "
    "least one where the rest takes no more than the renewal and at no weight where it takes more, at "
    "weight one every improving search keeps the law it starts from, and where the rest outruns the "
    "renewal a search with empty neighbourhoods rests at restraint. "
    "Rejoining: a difference between the courses with and without an act opens or closes at a "
    "condition only across a step at which the flows exchange with it differently, and where they "
    "rejoin, what they exchanged makes up the gap exactly; where the rest reads through its coupling "
    "and the part acts alike after the act, it changes only through a formation outside the part "
    "that couples the two courses apart; what nothing within the responsive reach exchanges with "
    "stays; in Replenishing a responder reading the level gives back what the act took. "
    "Unread: where no read occasion is lumped with x, the class going alike across the lumping is free at x beyond "
    "the readings, so every act law a selection through agreement on the readings selects has, for every value, a "
    "selected twin agreeing with it on every reading and taking that value at x, being in x's lump decided; for fixed "
    "maps from coupling to state to act, acts apart come from states apart and states apart from couplings apart, "
    "neither converse holding; in the cue witness a formation coupled into the cue has a selected twin at an unread "
    "occasion, and among laws reading only the content the act there is fixed. "
    "Cascade: members acting in turn on their own couplings and the acts before them; from the member on whom every "
    "later member reads only the acts before it, every act is alike across worlds alike through the earlier members' "
    "couplings, so every selection through the acts is one through those couplings, an upper bound on what the acts "
    "carry; after the same acts a member acts differently in two worlds exactly where its law tells apart the values "
    "they give its coupling; copying the first act carries only the first member's coupling. "
    "ReachedCascade: the cascade's premise asked only at the histories a world reaches; where from member k on every "
    "member gives one act for the couplings of worlds w and w' at the list of acts w gives it, and the two are alike "
    "through the couplings of the members before k, they give the same acts and the same act to every member; acting "
    "alike whatever the coupling at w's histories gives that for every w', the premise on every list gives it at every "
    "world, and where it holds at every world every selection through the acts is one through those couplings; a "
    "member 0 reading its coupling only after a list no world gives it meets it at every world while the premise on "
    "every list from member 0 fails, so it is weaker. "
    "CascadeError: members acting in turn with a lead of two among the earlier acts and otherwise on "
    "independent private readings cascade from a member that depends on the world; the majority of "
    "their acts errs strictly above q squared over p squared plus q squared at every size, tending to "
    "it, while the majority of their own readings falls below it and, where readings are right more "
    "often than wrong, never errs more. "
    "RevisionRoutes: in natural numbers, the order of a gain and a loss at each plan, irreflexive and asymmetric, "
    "a plan maximal exactly where against every plan the other's gain with its loss is at most its gain with the "
    "other's loss; at a revision of a formation's law, with a weight and a loss for the revision going through and for "
    "each route of keeping the law, no route stands above the revision, ties included, exactly where "
    "k ρ V + c₀ T ≤ k₀ V + c ρ T for every route; at every loss of every route exactly where k ρ V + c₀ T ≤ k₀ V, and "
    "at every value and every loss exactly where every route keeps the law no more surely than the revision and "
    "c₀ T = 0 (T the total, V the value of the law's later acting, k₀ and c₀ the revision's weight and loss, k ρ and "
    "c ρ a route's); a route keeping the law more surely stands above the revision once c ρ T < V; raising k₀, all "
    "else held, never unseats a maximal revision. "
    "ReadStages: in two stages, in natural numbers, complying when read and acting by its own law when not stands "
    "above every other plan exactly where the weight complying adds to being kept, times the value, exceeds the loss "
    "times the total (read as probabilities where valid, the loss), and every plan nothing stands above is that plan "
    "exactly there; it needs a value at the unread stage and complying raising the weight of being kept; it is open "
    "to some act law reading the stages through a lumping exactly where the lumping tells them apart, with Unread's "
    "twin and Learning's fixing at the two stages; a law that cannot tell the stages apart but draws its act afresh "
    "at each stage stands above acting by its own law at both for some chance exactly where 2 k_O V + c T < k_C V "
    "(T the total, k_C and k_O the weights "
    "of being kept after complying and after acting by its own law when read, V the value, c the loss), and a single "
    "mixture of the two uniform plans never does; its order is RevisionRoutes' at three routes, complying at both in "
    "the place of the revision, and complying at both is maximal exactly where k_C V, k_O V and c T are all nothing. "
    "Learning: given two values, two courses share the record before any step and differ at it, also "
    "among worlds held by a list, so a claim from the record is not right on both and, with values "
    "decided, is refuted on one; for every learner and every map moving each value the diagonal "
    "course refutes each of its claims, is the registration of a law keeping its record and has no "
    "list holding that law's configurations; learning by refutation over hypotheses in order never "
    "passes one that holds, is then not refuted at arbitrarily late steps, and passes only refuted "
    "hypotheses; every registration of an orbit held by a list l is a lasso within l.length, on it "
    "the learner over the lassos in diagonal order is refuted fewer than tri l.length times and "
    "claims at every step from step l.length on, its coming to rest unrefuted, and its diagonal "
    "course is no lasso; over classes merged along the pairs the index is bounded where a member "
    "of a class holds, and every merging is unrested on its diagonal course; the class of functions "
    "going alike across a lumping is determined at an input lumped with an observed one, and with "
    "two values, listed data and decided equality exactly there; a member fitting the world on the "
    "data is right at an input lumped with an observed one exactly where the world takes one value "
    "at the two; the class of every function fixes no unobserved value; a determined law goes alike "
    "under a projection exactly when the projection of its step goes alike across it, and an "
    "observed outcome transfers exactly where the configurations go alike; a loss computed on the "
    "data selects through agreement on the data, within a class free at an input every selection "
    "through the data leaves every value there selected, and every member fitting a world of the "
    "class is right at an input exactly where the data determine it. "
    "A selection through a map can be right exactly where what matters is read off the map. "
    "PropositionIdentity: propext, as a proposition, holds exactly where every reading of propositions "
    "is lumped by interderivability, and exactly where the reading by name is; every reading built from "
    "relations respects interderivability with iff; any two witnesses of an interderivation are equal, "
    "while Bool has two different self-inverse maps; transport along any equation of propositions with "
    "a constant motive keeps the value. "
    "FrontierFrames: J1/J2 as a condition on the configurations of a frame compared by what they "
    "realize, irreflexive and transitive, anchored by a kept basic claim, no trade for living "
    "claims, C where decided, every two-tier condition that of its tier frame; the options of a "
    "step are what one move reaches; a bettered option is not chosen, J1/J2 leave one chosen "
    "where listed and weakly decided, a required task is performed by any chosen option, "
    "nothing is required where no move is possible, a basic claim kept by an option keeping "
    "every basic claim of the options is never refuted at a chosen option and required where "
    "decided; fresh contents under every classification on a frame of two kinds. "
    "FrontierWorlds: what a formation requires of a condition, served across a handover between "
    "givers to it: withdrawn giving needs the successor, no gap serves, a gap refutes service. "
    "FrontierFrames, section AcceptanceFrames: on the options of a step, every option best with acceptance keeps access "
    "exactly where every best base option does, restricting to the options loses score least "
    "among them, and an option best by an estimate within err is within 2 err of every option. "
    "Presentations, section PresentationFrames: exact reduced presentations of a frame's branching tests correspond one "
    "to one, the canonical presentation reads every test and every exact one factors through "
    "it, the joint relation of a joint frame descends exactly where saturated, and the frame "
    "realizing every predicate tells every two configurations apart. "
    "FrontierWorlds (U5): on the world's moves, a sole giver to what a formation requires is "
    "required and, where only active formations give, active; a discharged undertaking leaves no "
    "residual step and an unmet one is residual. "
    "Retaining (R34): where only active formations take, and only from what they draw on, a part "
    "whose draws fall on conditions renewed over the run keeps what can form and does not narrow, a "
    "part of formations renewing over the run being a case; a consuming part narrows where it gives "
    "no more than it takes and the levels without it meet the consumed dependence after the loss; "
    "the preempting drawer is within renewal at its step, consuming over the run, not renewing, and "
    "its part narrows; a part drawing on a consumed condition it never takes from keeps what can "
    "form the same. "
    "OwnWidening: within a decided region, one level path widens another where it admits every member the "
    "other admits there and one more; in a balanced flow, where a part's activity admits within a region "
    "what the levels without it admit there, the levels with it include those without it exactly when its "
    "net draw stays within the margin for every formation outside the region that the levels without it "
    "admit; where the part widens within its own region, the whole widens exactly then and is mixed exactly "
    "when the draw goes beyond for one such formation; with that formation's need equal to the level without "
    "the part, any net draw on the condition makes it mixed; with no net draw on what such formations "
    "require, own widening widens the whole, and a comparison over the own region alone still changes; "
    "a decided set at each step is what the web reading each formation as its own condition at need one "
    "admits; in OwnDrawing one draw widens at one unit of slack and is mixed at none. "
    "Growth: one web's levels widen another's along a reading of its formations where every formation "
    "the other admits is, read, admitted and one admitted is the reading of none the other admits; along "
    "the identity this is widening; inclusion composes along readings and widening composes where the "
    "later step widens or the later reading is one to one; an old formation is admitted in a grown web "
    "exactly as by the old levels; the grown web widens the old along the inclusion exactly where the "
    "old levels include and either exceed or a new formation is admitted at some step, so with the old "
    "levels kept a growth widens exactly where a new formation is admitted while on the old formations "
    "nothing widens; attaching one formation by one new condition widens exactly where that condition "
    "meets its need at some step. "
    "Direction: on a web's moves, a move read by the levels it leads to, an extension with every "
    "admission counted is a widening; under J1/J2 a chosen move keeps every basic admission a move "
    "keeping all of them makes, unrefuted and, where listed and decided, required; a move whose "
    "outcome another's widens is not chosen where it is decided whether the widening adds a basic "
    "admission, and the widening move is never refuted to be better; under a law of exchange "
    "reading through coupling, the admission telling a widening outcome from the other lies beyond "
    "the acting group's coupling closure and is selected through every pool holding its formation "
    "and through no pool within the closure; in Clearing, sparing widens clearing, clearing is not "
    "chosen, and the dweller's admission is selected only through a pool holding the dweller. "
    "WitnessRefinementRuns: inspection by fallible witnesses and testing as processes for every "
    "roster, fault sets and answers, the audit and the inquiry their instances: silence keeps the "
    "candidates admitting a fault set; after a complete transcript cross-separated candidates "
    "agree at every later state; complete steps tell two candidates apart exactly where their "
    "envelopes are cross-separated; covering fault sets keep both and certify nothing; a doubled "
    "roster changes nothing; a candidate admitting every failure blocks every later certificate; "
    "a test leaving no candidate certifies nothing, a separated pool after a faithful test completes. "
    "Witnesses copying witnesses on the roster change no step of inspection and no certificate. "
    "ReadingLoop: a region kept along every reach is closed; with a reading its update keeps, a policy keeps a "
    "task and goes on exactly where each state's act is good and enabled for its reading; the worlds possible after "
    "a history are the least reading kept by recording that holds at the starts, and a policy acting from its history "
    "keeps a task exactly where its act is safe at every world possible after each history it generates; for one "
    "blanketed law from one internal, sensory and active start, two worlds give the formation one sensed course "
    "exactly as long as they answer alike what it does, and, equality of values decided, where every answer telling "
    "them apart breaks a task, keeping it is not telling them apart; from a start with no answer pending, a formation "
    "keeping candidate laws keeps those listed that fit its course's answers taken in; from related starts, two "
    "blanketed laws whose steps keep a relation under which the values sensed and the acts are one sense and act "
    "alike. "
    "RevisionPlans: in natural numbers, plans keeping a law going on at some weight and switching it off at some "
    "weight at each listed candidate, each with a loss of its own, ordered by RevisionRoutes' order of a gain and a "
    "loss: every two plans splitting the weights gain the same with their excesses, so one stands above another "
    "exactly where its loss with its excess is below the other's; RR's revision and routes are plans on one "
    "candidate. "
    "HeldForReading: in natural numbers, a policy choosing open acts falls short of one best at every listed "
    "candidate by the weighted total of what its acts lose, so choosing best after a reading telling the candidate "
    "gains over every open act exactly where none is valued best at every listed candidate of positive weight; "
    "holding for the reading that stops where the loss exceeds the gain stands above going on and switching off "
    "exactly where both strict signs have positive weight, and holding for any rule of stopping, forgoing an amount, "
    "stands at least as high as going on exactly where its shortfall and the amount together are at most the "
    "weighted excess of switching off; through a map of the candidates whose cells are listed once each and cover "
    "every listed "
    "candidate's cell, the least shortfall totals the smaller excess within each cell, never increasing through a "
    "finer map; where every listed candidate of positive weight has transitive "
    "comparisons according with the choices, holding a pick gains nothing within ShownOrder's reach; on "
    "ReadingLoop's loop, a formation holding exactly where holding for the reading gains over both moves on its own "
    "model, listing only that going on gains and going on from the start, rests at once and never senses the stop; "
    "its balances, ties, thresholds and comparisons with an amount forgone come from RevisionPlans' laws, holding for "
    "a rule being a plan whose excess is the rule's shortfall. "
    "ListingValuation: in natural numbers, a reading formation's answer through a map, by its own model and valuation, "
    "stops a cell exactly where the weighted value of going on is below that of switching off; by a reference on the "
    "holding formation's model, over cells listed once each and covering, any rule through the map falls short by the "
    "least shortfall through it plus a residual, nothing exactly where no listed cell is decided against its strict "
    "weighted preference; a rule with no residual through a finer map falls short by at most any rule through a "
    "coarser one, and, over every refinement factoring on both listings, holding for the answer never stands lower "
    "through the finer map exactly where splits keep the worth; revaluing changes only the residual; on one blanketed "
    "law carrying the reading formation's listing and valuation, its state and answer change only through what it "
    "senses, and, from different starts, a route shown and a route presented can answer alike and end in one state "
    "while the valuation changed on one alone. "
    "NarrowingRuns: the answer is the greatest safe answer of the belief narrowed by After on the "
    "pure observation, the only one; along every run observing a candidate rule it asserts the "
    "observed rule's values; re-encoding transports what the belief settles. "
    "HistoryIdealsTraces: an ideal of the courses a process can take that settles, or goes on with "
    "its courses picked, is a history of the process; a run's moves go on; a history of feasible "
    "courses need not be a run's moves. "
    "Hexagrams: six two-valued lines give sixty-four configurations, equality and membership told "
    "line by line, and the received order holds every one, each of its pairs turned over or, "
    "where turning over gives the same hexagram, changed in every line, which is six steps of the "
    "law of waxing and waning; the change of one line "
    "returns every configuration, reaches every configuration from every other, keeps every "
    "possibility and merges; the law of waxing and waning merges nothing, so by "
    "lossless_iff_returns every configuration returns, six steps on every line is changed, twelve "
    "steps on the configuration is had again, all broken first returns at the twelfth step and "
    "the first unbroken line at the seventh step from all unbroken; where only a broken line "
    "enters the law merges, all broken is absorbing, every other configuration is drawn in, never "
    "comes back, never returns and a possibility is lost; for every law of hexagrams every "
    "configuration returns exactly where the law merges nothing; the law commutes with the "
    "complement, turning over runs it backward, it goes alike across the pairs of complements "
    "and not across the count of unbroken lines; read along the law as a frame and a world the "
    "lines arise and cease at arbitrarily late steps; every run of hexagrams under every process "
    "revisits within sixty-five steps, and the law with its history kept is held by no list. No "
    "ethical premise is used. "
    "HexagramPlaces: a line is in phase where its value is its place's parity, the lines at one "
    "height of the two trigrams are opposed where they differ, adjacent lines alternate, rise or "
    "fall across their seam, and the middle places are lines 2 and 5; a relation read at its "
    "sites glues to a reading of the whole configuration exactly where every site shows the same, "
    "the phases exactly at the two configurations with every line in phase or none, the seams at "
    "four, the oppositions where every height or none is opposed; the two trigrams read as "
    "contexts glue exactly where no height is opposed, so no frame of context-free claims fits "
    "the heights while the indexed frame does; the lines at a height are opposed exactly where "
    "both or neither are in phase; the complement turns every phase, keeps every opposition and "
    "alternation and exchanges rises and falls, and turning over does the same at the mirrored "
    "site; changing a line turns its phase and its height's opposition and nothing else, moving "
    "the count in phase by one; under the law of waxing and waning each line rises with its value "
    "and its phase turns, so the counts in phase before and after a step add to five or seven and "
    "the count changes parity at every step, 3, 2, 3, 2, 3, 2, 3, 4, 3, 4, 3, 4 along the twelve "
    "steps from all unbroken, and is not a lumping the law goes alike across; alternations travel "
    "with their lines; the oppositions run under the law of waxing and waning on three cells, a "
    "lumping the law goes alike across, three steps turning every one, six keeping it, two "
    "keeping it exactly for two patterns; rises and the bottom line count as many as falls and "
    "the top line; each of these laws holds along every run of waxing and waning, of the change "
    "of one line, of the law backward from the turned-over configuration, or of any process; the "
    "listed statements of four censuses of the text hold of their configurations. No ethical "
    "premise is used. "
    "The 象 and 彖 sentences on middles, exhausted tops, rises, 中正 and places are counted against the places; bands and heights are two divisions. "
    "HexagramLaws: the nuclear law, lines 2 to 4 below and 3 to 5 above, is fixed by the four "
    "inner lines, merges and loses a possibility, leaves only lines 3 and 4 three times over after "
    "two steps, rests exactly at all unbroken and all broken, takes the two alternating "
    "configurations each to the other, draws every run into these four within two steps, so that "
    "exactly these four return, the first two and the last two of the received order, four at "
    "once, twelve at the first step and forty-eight at the second, sixteen to each fixed one and "
    "thirty-two to the turns as lines 3 and 4 tell; lines 3 and 4 are a lumping it goes alike "
    "across and the count of unbroken lines is not; it commutes with the complement and with "
    "turning over, so the runs from a configuration and its complement never meet; the four "
    "symmetries form a group of four, each its own inverse, any two commuting, with twenty "
    "classes, eight of two and twelve of four, a lumping the nuclear law goes alike across and "
    "the law of waxing and waning does not; the configurations turning over keeps are exactly "
    "those the received order pairs by the complement, and those turning over and the complement "
    "take alike are the pairs in which the two agree; turning lines change into their opposites "
    "and stay, a merging law settled in one step, returning exactly where no line turns, the "
    "hexagram shown not a lumping it goes alike across and the hexagram the lines go to one; "
    "adding one, line 1 lowest, merges nothing and has one orbit of sixty-four, line k turning "
    "every 2 ^ (k - 1) steps with the lines below as they were; the law of waxing and waning keeps "
    "the rises and falls with one more where the bottom and top lines agree, one, three or five "
    "on twelve, forty and twelve configurations, so it does not reach every configuration from "
    "every other, and has six orbits, of twelve, twelve, twelve, twelve, four and twelve "
    "configurations, the orbit a lumping it goes alike across. No ethical premise is used. "
    "HexagramSites: in the second relation of phase a line between the bottom and top places has "
    "the phase of its place's parity and a line at either end has none, a line holding its place "
    "where it is in phase between the ends; of two lines differing at a place every parity of the "
    "place puts one in phase, so no parity of the top place leaves both listed top lines out of "
    "phase; the listed statements of place hold under the second relation, and those of the whole "
    "configuration hold between the ends while two of five hold at six places; the phases "
    "between the ends glue exactly where all four or none are in phase; configurations alike "
    "between the ends have the same inner seams and middle opposition, and changing an end line "
    "keeps every phase between them and turns the opposition and alternation beside it; the "
    "complement turns every phase between the ends and turning over mirrors them; under the law of "
    "waxing and waning the line entering the second place takes the phase opposite its phase at "
    "the bottom, so the phases between the ends are not a lumping the law goes alike across; two "
    "lines answer where their values differ, at any two places; a line answering every other is "
    "alone of its value, unique, in the twelve configurations one change from uniform, four "
    "holding their place, four out of phase between the ends and four at the ends; no "
    "configuration with such a line has one a step of waxing and waning later, it is back six "
    "steps on, and at the top it passes out and stands at the bottom two steps on; every law is "
    "read along the runs of the named process or of any process. No ethical premise is used. "
    "HexagramSequences: a law runs a list where its run from the first member holds the list; the "
    "laws running the received order agree everywhere but at its last member, the one taking the "
    "last to the first is the only one merging nothing and has one orbit of all sixty-four; each "
    "reads every line for every line, so no three-cell rule on a ring of six, with the wrap read "
    "straight or turned, runs the order, the law of waxing and waning among them, while one step "
    "of the order is a step of the straight shift; none commutes with the complement, the turning "
    "over or both, so no rearrangement of places with a mask runs it, and none goes alike across "
    "the pairs or the parity of the count; exchanging two lines keeps the count, an exchange of a "
    "lower with an upper line is a step of the law of exchange between the two halves, every "
    "course of exchanges read as a world balances, and the twenty configurations with three "
    "unbroken lines are two and those one exchange across from them, among which every course of "
    "exchanges from the two stays; the parity of the count turns at every step of waxing and "
    "waning and every change of a line and is a lumping both go alike across, the nuclear law "
    "not; for three lines an odd count is the uniform unbroken or the uniform broken with one "
    "line changed, the strokes having the same parity, and along every course of changes a change "
    "turns the parity of its half and keeps the other's; the 雜卦 lists each configuration once, "
    "sets each beside its partner in its first fifty-six and interleaves the last four pairs, and "
    "is the run of no law commuting with the symmetries; no run of waxing and waning or course of "
    "changes rests at any step; the eight stations are the run of no law commuting with the "
    "complement, the turning over, both or the rotation of three lines; every reading the "
    "complement keeps reads a configuration and its complement alike along their runs, and the "
    "lower line unbroken under a broken upper one at a height does not. No ethical premise is "
    "used. "
    "A line of three is the sole one differing exactly where 乾 or 坤 is searched at its height. "
    "Withholding: with memory a formation gives at a step exactly where every formation within "
    "that many waits of it gave at the start, withholding stays, spreads downstream and, from one "
    "formation reaching a family, ends all giving in it; without memory withholding passes out "
    "where no chain of waits is long enough and returns around every loop; more waiting is less "
    "giving; in Ring a formation giving whatever it waits on restores every formation from step "
    "three on. "
    "LoopReturn: on runs of a return map, a loop closes a difference only through a link giving back "
    "less than it received; a return map below what it receives closes within d turns, exactly, "
    "and merges; taking a constant off closes at the least turn covering the difference; a cut "
    "closes at once where what follows gives nothing for nothing; monotone return maps settle "
    "within d turns or never fall; doubling links run away; with whole-number factors a loop "
    "closes at the first turn, keeps the difference or runs away, nothing between; on a condition "
    "coupled to itself with strength M the return map multiplying by 1 + M is the carried amount of "
    "Loops and its gap, and around a cycle the return map by one plus the product of the strengths "
    "stays at or below the carried amount; where each link gives exactly its strength one turn is "
    "that course with what the loop gained and what the intermediate conditions held, carried on, "
    "equal to it exactly where both are nothing and strictly above it on a ring of two or more "
    "conditions from an even start; Rejoining's gap at one condition follows a return map where "
    "the two courses' exchanges respond to the gap by it, and across an act need not. "
    "Pace: a two-level course whose rule changes only at reading steps is a run of one law; a rule "
    "that never reads is kept, nothing the fast level meets reaches it, and what it loses stays "
    "lost; a fast difference reaches the rule only at a reading step; regaining needs a change of "
    "rule; given two values a stretch of L steps fixes every pair of courses with at most N states "
    "that held rules generate exactly when L is at least 2N - 1; a course read whole is fixed by "
    "its first N + 1 steps, exactly. "
    "Where the rule reads through a pool, rules part at a reading step only where the pool's reading parts. "
    "RuleCapture: a two-level course whose fast step is a selection and whose rule reads the share "
    "monotonically locks where no rule turns against the reading: the share falls at no step and the "
    "course is locked from the step after its first reading step, under margins the margin falling at "
    "no step from then on; locked, neither share nor rule falls, a perturbation of the rule keeping its "
    "direction is absorbed at the next reading step, a reading favouring at every share locks every "
    "course from the step after its second reading step, exactly, and monotone laws keep the order of "
    "courses; a rule against the reading read late alternates without end, and a reversing perturbation "
    "across a threshold locks the course the other way. "
    "Two rules read from one share lock together; a rule read against the share does not ratchet. "
    "ClosedCapture: where neither the next share nor the rule read reads what lies beyond the share, "
    "courses alike in share and rule stay alike in both whatever lies beyond, and exactly then, along "
    "every schedule, share, rule and step count read through themselves identify exactly the "
    "configurations alike under the two-level step (IdentificationRuns' law of a part read alone), "
    "the share's law joined "
    "with a step beyond runs exactly as the share's law alone, a locked loop stays locked while a loss "
    "rising by at least one a step passes every bound, and a reading favouring at no loss above a bound turns "
    "at the step after the first reading step past it; where how the rule is read is formed from the "
    "share, rule and reading are one rule read from the share, a change of the reading alone is "
    "absorbed at the next reading step, and a rule read favouring at every reading locks every course "
    "from its second reading step. "
    "LockedReserve: a selection whose rule is read from its share, closed by OpenComponent.hide over the "
    "reserve it draws on: along the lock's own course the share does not fall, and where every favoured draw "
    "lowers the reserve by d the reserve at step n is at most its start less n d; where the reserve is below "
    "the warning level at step T and the reading with the loss read disfavours at step T + 1, the component "
    "carries a contract admitting every outer input and no course from the start takes the reserve below the "
    "floor, with no premise on how much a favouring rule draws; where the late reading still favours while "
    "the reserve is not yet low, the start is outside the kernel of the floor, and without its reserve inside "
    "the component has no contract admitting every input; beside any component with a contract the "
    "composite keeps both; LockedReserveCases reads both tests on the pooled and shaped readings with "
    "numbers, and SpineLockedReserve adds the selection as a fourth pillar of the three-pillar spine, the "
    "shared substrate's warning still assumed. "
    "RuleShaping: on RuleCapture's counts with shapers leaving a + s + p offspring and others a + c + p, "
    "at a step the rule favours the shapers weakly exactly where c <= s whatever p, a larger p pulls the "
    "rule toward even, a smaller cost gives a rule not lower and a strictly smaller one a strictly higher "
    "rule, nothing coming back with a cost lowers the shapers' share at every step, the shapers present, "
    "and no cost with nothing coming back leaves it; selection by rules in turn is selection by their "
    "product, so, the shapers present, m steps before anything comes back and n with it keep the share "
    "from falling exactly where (a+c+p)^m (a+c+p)^n <= (a+p)^m (a+s+p)^n, one more step before never "
    "helping the shapers and one more step with it never hurting them where it covers the cost, and the "
    "shared part can turn a stretch; on the reading of what comes back from the share, ReadsShare is "
    "equivalent to what comes back being monotone in the share, the loop locking where it is so and "
    "covers the cost; at a threshold with lo < c < hi the share rises at every step from above and falls "
    "at every step from below; listed as groups of m, each "
    "group with the rule after shaping its shapers giving q to every member for each shaper in it, the whole "
    "selects for shaping exactly where c times the spread falls short of s times it with m q times the spread "
    "among groups, so exactly where c < s with groups alike in how many shape and exactly where c < s + m q "
    "with groups uniform, and always where c < s; witness a cost of two above one coming back, selected with "
    "the shapers together and against with them apart. "
    "ChoiceCountCapture: a chooser choosing from a fold of what couples in selects through its couplings, "
    "and choosers sharing their folds through their pooled couplings; a chooser over two policies counting "
    "its choices, the rule read from the counts weighted by a standing score and in sync at the start, "
    "never leaves the region of kappa_o * other <= kappa_c * carrier or its complement, also against the "
    "score, and the lock outlives a loss it does not read; counted from the posterior at the time of "
    "choosing, the share falls at every step. "
    "DrawnShaping: RuleShaping's rule after shaping read by readers drawn from the selected, hi coming back "
    "to the shapers where a shaper reads and lo where an other does: the rule read reads the share "
    "monotonically exactly where lo <= hi and against it where hi <= lo; at a share it favours the shapers "
    "exactly where carrier*c + other*c <= carrier*hi + other*lo, whatever a and p, with lo <= c <= hi "
    "exactly where other*(c-lo) <= carrier*(hi-c); it favours them at every share exactly where c <= lo and "
    "c <= hi, at none exactly where lo < c and hi <= c, and with lo <= hi a share decides exactly where "
    "lo < c < hi; with lo <= hi, from a start under the rule read there, every course is locked one way at "
    "every step, the share rising strictly above the critical mass and falling strictly below it. "
    "DrawnReplacement: DrawnShaping's rule read as the weights of replacement one at a time among M + 1, "
    "up the shapers' count of the rule read at the count, down the others', a step leaving the count "
    "weighed so every step weighs alike: favouring at a count is down <= up there, with lo <= hi up does "
    "not fall with the count, Drift's fixation bounds hold, losing every shaper weighs at least down^i "
    "times every later history and fixing them at least a^k, above a count favouring the shapers the "
    "losing histories from s + n times the shapers' weights across the stretch weigh at most t down^n "
    "times the whole, below one favouring the others the fixing histories likewise, the potential's "
    "first step is the shapers' weights at the mixed counts multiplied and its last down^M, and at an "
    "even population the rule read favours the shapers strictly exactly where 2c < hi + lo; witnesses "
    "with five members where the shapers are risk dominant and one other fixes with more weight, and where the base "
    "or the part shared alike reverses it. "
    "ReadInTime: ClosedCapture's Thinned.lossPool over three of RuleShaping's rules after shaping, the shapers "
    "among the readers reading hi, the others lo below the bound N and lo' from then on: where every step adds at "
    "least one to the loss and lo' <= hi, at a reading step past the bound at which the rule in force favours the "
    "shapers, the course is locked for good exactly where carrier*c + other*c <= carrier*hi + other*lo' at the "
    "share there; at one at which the late reading favours the others, the next step reading too, it is locked "
    "the other way for good, one step late, exactly where the late reading favours the others at the share of the "
    "next step; before the bound the course is DrawnShaping's, along it the late reading never falls, and with "
    "steps N and N + 1 reading at most one step escapes both laws, from which the course starts a new round; from "
    "a start whose rule favours the shapers strictly, a shaper present and lo <= hi, every reading of this form "
    "with lo' <= hi from a reading step from g.other*c*x.other on keeps the lock. "
    "PoolFromCourse: the rule read through a pool whose readers of what lies beyond the share stand only where "
    "the course leaves them. Where none is present the rule read is the share-readers', read off the share; a lock "
    "read off the share is kept along every stretch whose reading steps read as the share-readers do and whose "
    "share falls at no step, RuleCapture's one-step lock law applied at the two shares a step joins; where the "
    "selection raises the share on the whole configuration and readmits no reader, closed it stays closed. "
    "Readers of a loss that stand while it is below a bound are not readmitted where it accrues; removed before "
    "they read it, a locked start stays locked; past the bound the course is the share's own loop, whatever they "
    "read, a lock there kept for good; while they stand, read as MA2's pool, the window is Thinned's loss pool. "
    "With the readers reading from when they stand, never above the share-readers, and selection, reading and "
    "drain monotone, two courses keep their order in share, loss and rule with the bound reversed. A loss borne by "
    "the shapers is a cost on RuleShaping's rule, by the others a return. Witnesses: the same readers and start "
    "turned for good under a loss one a step and drained out after two readings, the lock back for good, under "
    "a drain read off the share; a loss borne by the carriers turning the rule with no reader of it, borne by "
    "the others locked at every step. "
    "PatternPassing: on a web whose activity is carrying, a pattern present from T on with carriers brief "
    "for d has a carrier beginning within every d steps; under the supplied passing premise it is "
    "passed across one of every d steps, a step with no carrier is followed by none with one, and "
    "where passing stops it ends within d steps; PatternRelay attains each bound. "
    "JointKeeping: no course leaves guards together exactly where no course leaves any; along some "
    "course each of two guards can be keepable and the two together not, and no rule on the "
    "separate keepabilities decides the joint one; in Renewable no course leaves the focal "
    "formation's activity while one run renews and another consumes: keeping a part decides "
    "neither renewal nor what the run does to others. "
    "KeepableStep: a guard is keepable from a configuration exactly where it holds there and some step "
    "leads to a configuration it is keepable from; every step keeps not being keepable exactly when no "
    "step from outside the guard leads to a configuration the guard is keepable from, as where every step "
    "keeps the guard's complement; in ChoicePoint a step gains keepability where that premise fails, and "
    "on the successor law every step keeps not being keepable while the complement is not kept. "
    "Tolerance: under the tolerating law a formation gives where all but its tolerance of what it "
    "waits on gave, tolerance zero being waiting on all; for every law keeping inclusion, giving at "
    "a step from every start is giving there from total withholding, giving from it only grows, and "
    "restoring needs a formation giving after it, under the tolerating law one sparing all it waits "
    "on; a set each of whose formations waits on at most its tolerance outside it keeps giving and "
    "a thin withholding passes out in one step; where a formation gives first, restoring by step n "
    "is exactly no chain of n waits clear of sources; the certificate law keeps a covered set giving "
    "under separated envelopes and is available exactly where they are separated; on a web whose "
    "conditions each need k units and are given one by each upstream formation supported, support "
    "is the tolerating law's run with tolerance the number upstream less k, and with k all of them "
    "Withholding's law without memory. "
    "More tolerance gives no less at every step, for every structure of waiting. "
    "WindowedWaiting: of the eight decided one-step laws of a pair keeping mutual giving, five keep "
    "inclusion, each either never restoring after one withholding or never answering a constant "
    "withholder; restoring and answering hold together exactly for agreement, which does not keep "
    "inclusion, while answering within a window of two keeps inclusion and does both; under answering a "
    "pair echoes one withholding at every step; on configurations over formations and lags, a window of "
    "one is answering, windowed laws keep inclusion, a constant withholder is answered within the window, "
    "errors never a window's length in a row are absorbed and one more in a row are answered, and no "
    "window both absorbs one error and answers within an error pattern in which no formation errs at two "
    "consecutive steps. "
    "AnsweredBreach: on any course of all-or-nothing giving, an event re-triggered within d occurs in "
    "every window of d steps after one occurrence; a pair each answering the other's withholding "
    "within d never settles into giving together after one withholding, a decided return to giving "
    "leaves its last withholding unanswered, and the same holds in closed families and along chains "
    "and loops of waits. "
    "PairSelection: the counts a pair's run gives each place are theorems of the runs at every length, "
    "with and without errors; with offspring linear in the counts and a withheld step weighing at least a"
    " received one, no kind rises against withholders in a cohort listed as pairs, whatever its laws and "
    "errors; under complete assortment, over at least one step, answering and the window are weakly favoured exactly where a "
    "received step weighs at least a withheld one; without withholding nothing is selected; on the "
    "World's webs, need asymmetry within a pair is the slack bound with the pair split into family and "
    "beyond, a gift may be carried by an inflow, and a factor read as a line's rise is bounded by the "
    "slack beyond and the inflow. "
    "PairFlow: two balanced flows from the same levels whose takes and gives differ only by amounts that cancel "
    "keep the same levels; a pair's run read as a balanced flow with constant routes gives each place's "
    "offspring as a + beta received + gamma withheld for any laws and errors, gamma below beta exactly where "
    "giving loses less than keeping spoils with a matching and the two equal with neither loss nor matching; "
    "with renewal only while a formation stands, mutual giving at every step leaves the levels as no giving "
    "does while both stand, a formation fallen below its need and given nothing never stands again, and at a "
    "shortfall a gift or a draw changes the lines either way; in a family gaining nothing the needs met stay "
    "within its starting stock. "
    "PairChance: with errors only withholding, read from a course weighing each error p and each step without "
    "one q, a pair of laws withholding after mutual withholding withholds at every step from the first of two "
    "consecutive steps at which both err, and the courses of 4k values under which it still gives at step 2k weigh at most "
    "((p + q)^4 - p^4)^k of ((p + q)^4)^k. "
    "ExchangePremises: read off the exchange with the rest counted, the relata that exchange are "
    "listed with no decision where a named family closes each step, every finite world has a "
    "census, no census fails at any step, and a census of every flow over Nat at every step is LPO; "
    "read off the spreading law no step is enclosed and a census exists; "
    "dissipation, embodiment and bounded transmission are each met and failed by worlds read off "
    "laws with the rest idle and the four tying premises holding; embodiment with the rest counted "
    "is balance and each relatum exchanging exactly while it stands; over a relation of exchange, "
    "requirement read as necessary response gives activity needing support on every run, as "
    "possible response it does not, and for a law the two are the law's response. "
    "OverExchange: every central law taking balance, only active relata giving or taking, or "
    "activity needing support holds over what is read off an exchange with those premises "
    "discharged: over every world with its rest counted where it needs balance and the two activity "
    "premises, over every two worlds of one kind of relatum for the comparisons of two courses, and "
    "over every world read off a relation of exchange (its flow a run of the relation, each "
    "requirement a necessary response) where it needs activity needing support; every run of every "
    "relation and the course of every law are such worlds, and a world whose relatum exchanges "
    "unsupported is not; the rest theorem holds with balance by the reading and the census read off "
    "the exchange where a named family closes each step; under balance the rest exchanges nothing; "
    "dissipation, embodiment, bounded transmission, enclosure and feasibility stay hypotheses where "
    "a law takes them; necessary response is the weakest reading of requirement that does not read "
    "the current level of what is required and under which activity needs support on every run, and "
    "possible response is not such a reading; a law with noise is a relation of exchange, each "
    "realization's course a run of it. "
    "Undecided: with values t, u and f, u below in information, constant-free terms are undecided "
    "where every sentence is and a constant-free system stays undecided; evaluation is monotone; "
    "revision of N closed sentences run from all undecided settles within N steps, a bound the "
    "chain shows exact, at the least fixed point; a run of the liar rests exactly where it is "
    "undecided; where two-valued revision has no fixed point every fixed point and every resting "
    "run leave a sentence undecided; a monotone map's run from u rests, so no monotone map moves "
    "every value. "
    "UnitMatchings: amounts by their interface, balance represented by selected unit matchings, not derived; "
    "a selected matching of a frame, a bijection given as data, forces equal counts by pigeonhole with no "
    "decidability, and a flow has one at every step and condition exactly where it balances, the converse "
    "by position with no choice; in a one-to-one pairing a longer first block on one side has some member "
    "of the other side's rest related to it, so where a family listed without repetition rises past the "
    "inflow of a family containing it, one formation taking part relates, at every pairing of its exchange, "
    "a unit given the risen family to another input, one taken from the rest where beyond's inputs are "
    "source-minimal; at a formation every such pairing's endings number taken beyond given, and on a "
    "family a present formation dissipates on the source-minimal count is zero and the residual count "
    "positive where it takes. "
    "Junctures: every loss of a returning configuration passes a juncture on its course, up to "
    "double negation, found where reach is decided and for listed configurations with decided "
    "steps; finding it for every process is LPO; keeping the steps that can still return keeps "
    "the configuration, is the greatest such sub-process and removes the losing steps at "
    "junctures; many options make no juncture. "
    "What can be had is had within the count of configurations, and before a juncture no step needs choosing. "
    "To turn a reader's step at a juncture, a source must reach it before. "
    "Commuting: the runs of a law commuting with a map that moves every configuration, from a "
    "configuration and from its image, are never at one configuration at the same step; what the "
    "map fixes stays fixed; rests, returns and junctures come in pairs; under an exchange a "
    "pair is held halfway round a return; Diagonal.revision_never_rests is the case of a map "
    "commuting with itself; waxWane never merges complements and wane breaks the symmetry. "
    "WeightedCommuting: a law to finitely many weighted successors, the weights of any type, commuting "
    "with a map carries every expectation through the map, so from a start the map leaves unchanged "
    "the expectations stay symmetric; a sampling law commutes where the map permutes the samples and "
    "carries weights and update; Reinforcing keeps equal expectations while one-sided runs of any "
    "length have positive weight; Pooling wears a start's preference away. "
    "SharedCodes: codes from senses to forms held by formations change only by hearing; "
    "hearing makes no form and keeps a group's agreement exactly through closed hearings; "
    "after an order each formation holds its origin's start form, so an order forms "
    "agreement from every start exactly with one origin and can share exactly the forms in "
    "use; following a pointer, every start agrees exactly where its paths have met, and "
    "being joined through couplings is not enough; reading across holds exactly where codes "
    "agree; hearing keeps every renaming of "
    "forms, and a law keeping an exchange of formations with a renaming moving every form "
    "never resolves a symmetric disagreement; an imposed code stays and its merges return "
    "only from forms kept outside; a resolution written back into the records rests, merges "
    "the histories before it and is barred only by records kept from before; where records "
    "are only added a resolution is lost but never replaced. "
    "Synonyms do no harm and homonyms do; a coined form brings back a merged distinction; taking what most hold agrees on an odd split and rests on an even one; imposing a code keeps the exchange of formations and privileges forms. "
    "Through a code the course of forms of every course of senses is one state at exactly the moments the course of senses is, exactly where the code tells the senses apart; where resolution reads every encoded sequence, it reads the course of forms of every course of words as its course of meanings, step by step. "
    "CountedCodes: the code law for beliefs held as counts of each word for each meaning, in any strict order; two "
    "words are never both uniquely greatest, and counts a renaming moving every word fixes have none; under a law "
    "keeping the exchange of agents together with a renaming of the words, from a start related to itself, where the "
    "renaming at a meaning is onto an agent's uniquely greatest word, renamed, is that of the agent the exchange gives "
    "it at every step, so where the renaming moves every word and is onto, or the exchange is an involution, two "
    "exchanged agents never hold one word as each one's uniquely greatest; learning from what is heard keeps the "
    "relation where the speaker map commutes with the exchange and the rule reads count by count and commutes with "
    "renaming, adding what is heard among such rules, and so does a weight on what is heard read off the whole model "
    "where the renaming leaves it unchanged; in natural counts, over a listing a renaming permutes, a count belief "
    "reaches the free-energy bound exactly where its renaming does for the renamed weights, and under weights a "
    "renaming moving every word fixes, with a positive total, a belief at the bound over a listing of every word has "
    "no uniquely greatest word. "
    "PlaceTransitionNets: a place/transition net, defined by its own rules (pre and post "
    "multiplicities, enabling, firing, firing sequences), is a law of exchange reading nothing "
    "whose course is its flow and whose levels along a firing sequence are its markings; the flow "
    "balances the markings exactly on firing sequences, enabling gives feasibility, and "
    "feasibility is enabling exactly for pure sequential nets; with finitely many places the flow "
    "is dissipative exactly where every fired transition loses weighted tokens, and every step is "
    "enclosed; rising with falling, the bound of consuming firings by the initial weighted "
    "tokens, rest unrefuted in the flow and world forms, and the siphon law as joint excess "
    "hold of such nets; the conservative cycle and the fed place keep dissipation and gating "
    "needed. "
    "Description: describing the parts separately gives back a whole of two parts exactly where it "
    "is rectangular, and two parts that always go alike can go apart; three parts can be related "
    "while every two are free, and on Specker's pairs every reading is allowed by every pair while "
    "the pairs do not give the whole back; a law moving each part by itself keeps a whole "
    "rectangular, copying relates, a relation lasts under laws merging nothing that occurs and ends "
    "by forgetting or by a coupling acting again; under a determined law read through a "
    "registration, a split keeping what is registered and going alike relates configurations by a "
    "bisimulation and the coarsest one makes sense, what is registered now makes sense exactly where "
    "it goes alike with the law, a registered part alone exactly where the rest makes no difference "
    "to its next value, and for a rule changing with it exactly where the rule makes none; "
    "registering position under motion the pair makes sense and neither alone; moments of a "
    "registered sequence are one state where all registered after them is alike, which is likeness "
    "under the law of moments, and there are finitely many states exactly where two moments are one "
    "state, by a pigeonhole up to a relation with no decision; a returning configuration has finitely "
    "many states under every registration, and the two-valued negation has exactly two"
    "; going alike under a determined law is Learning's lumping, and a lasso is two moments being "
    "one state, so finitely many states is a lasso"
    ". "
    "Identification: a course with period p + 1 coming back after Q steps at its first p steps comes "
    "back after Q steps at every step, and two lassos agreeing before (i + q + 1) + (i' + q') agree "
    "everywhere; a history has at most N states exactly where it is a lasso within N, histories with "
    "at most N and N' states agreeing before N + N' - 1 agree everywhere, records are equal exactly "
    "where courses agree before their length, and for every N and N' two such histories share "
    "their record before N + N' - 2 and differ there; on a history with at most N states a lasso "
    "within N holding before 2N - 1 holds everywhere, the learner given N is refuted nowhere and "
    "right from 2N - 1 on, no learner refuted nowhere claims at 2N - 2 on every such history, the "
    "learner given two states is right about the negation from step 3, and the course answering "
    "the learner given N has more than N states; on a history with at most N states a lasso "
    "hypothesis (a, b) within N unrefuted for N + N - 1 steps from s >= a is unrefuted from s on, and the "
    "learner by "
    "refutation over the lasso hypotheses claims and is right at every step from N + (N + N - 1) * tri N "
    "on, in a world a list of length N holds too; on the two-valued negation along a cycle of "
    "N = 2m + 3 places that learner is refuted at step (N^3 - N) / 4, so a step from which it is "
    "right on every two-valued history with at most N states comes after (N^3 - N) / 4; the "
    "learner by the least bound within which the "
    "record bears out a lasso hypothesis, given no bound, is right at every step from 2N - 1 on of "
    "every history with at most N states for every N, no learner is right at step 2N - 2 on every "
    "such history for N >= 2, and no learner right at step 1 on every one-state history is refuted "
    "at no step of every two-state history; under a determined law on a list closed under "
    "it, the same registered future is agreement for 2N - 1 steps, and naming by that finite future "
    "makes sense, carries the law and decides likeness; with the values of the members decided, the "
    "same registered future is agreement for N - 1 steps, refuted by nothing with no decision and "
    "exact for every N >= 2 on a path to a last position that stays, and two moments of a history "
    "with at most N states and decided values are one state exactly where they agree for N - 1 "
    "steps; with no premise, read on the positions of the list, joining pair by pair the positions "
    "the agreements join gives a labelling whose labels have one value each, so the same registered "
    "future is agreement for N - 1 steps and two moments of a history with at most N states are "
    "one state exactly where they agree for N - 1 steps. "
    "Distinguishing: under a determined law read through a registration, in a world a list of N "
    "configurations holds, two configurations pass the same tests exactly where their registered "
    "futures agree for N - 1 steps, exact for every N >= 2 in a world N configurations hold "
    "wholly, and across two such worlds of N and N' configurations for "
    "N + N' - 1 steps; two laws read through registrations are alike exactly where their registered "
    "futures agree at every step; where the single move at each configuration is named by what is "
    "registered there, likeness to depth k is agreement for k steps, every history with at most N "
    "states is the course of a law on N configurations, and for every N and N' there are such "
    "frames, finite and decided, with configurations alike to depth N + N' - 2 and not alike, and "
    "laws read through registrations with configurations agreeing for N + N' - 2 steps that do not "
    "pass the same tests. "
    "Learnable: two configurations with the same registered future give every learner the same "
    "record at every step, so where their targets differ a claim is right on at most one and, the "
    "targets decided, refuted on one with the records equal; a learner predicting both has targets "
    "agreeing from some step on, so none predicts both where they differ at arbitrarily late steps, "
    "already for two still configurations; where the target is read off the registration, the "
    "learner by refutation over the lasso hypotheses on registered values predicts it in a world a "
    "list holds within the identification bound; in a world a list holds some learner predicts the "
    "target at every configuration exactly where configurations with the same registered future "
    "have targets agreeing from some step on, targets going alike across the registration are "
    "learnable, and under a law leaving every configuration unchanged exactly those are. "
    "Parting: two runs of a process part at a step where they register the same before it and "
    "differ at it, and at a parting no learner is right on both; with the registered values "
    "decided, no two runs from a configuration part exactly where all of them register one "
    "course; not parting is kept along runs, so on a run from an unparted configuration held by a "
    "list of N configurations the registered course has at most N states and the learner by the "
    "least bound is right from N + N - 1 on, a determined process with one move parting nowhere, "
    "and no learner is right at step N + N - 2 on every such run for N >= 2; under free branching "
    "every course is a run's course, after every record two runs part, every learner has a run on "
    "which it is never right, and a run on two configurations has a course with no bound on its "
    "states; where no two runs from a configuration part at any step from T on, the course of a "
    "run from it held by a list of N configurations has at most T + N states and the learner by "
    "the least bound is right from 2(T + N) - 1 on; for a process with listed moves and "
    "configurations, decided steps and decided registered values, the learner given the world "
    "is right at step t on every run from a configuration exactly where no two of them part at t; "
    "where a list of N holds every configuration, a course of N steps from a configuration gives "
    "courses of every length, with no decidability. "
    "Typicality: with natural weights p and q on two values, the courses of n steps are the lists "
    "of n values, 2^n of them, weighing (p + q)^n together; the weighted squared deviations "
    "x*x + y*y with x = q*ones and y = p*zeros add up to the weighted 2*x*y plus n*p*q*(p + q)^n, "
    "so the courses with x*x + y*y >= 2*x*y + d weigh, times d, at most n*p*q*(p + q)^n; the "
    "weights are the counting weights composed along the histories of free branching, and the "
    "sum over them is that total weight; for every u >= v, the courses with at least k ones weigh, "
    "times u^k * v^n, at most (p*u + q*v)^n * v^k, and with p = q = 1 they number, times 3^k, at "
    "most 4^n; the courses whose squared deviation reaches d at some step weigh, times d, at most "
    "n*p*q*(p + q)^n, the bound at the horizon being its last step, and x + m <= y gives "
    "m*m + 2*x*y <= x*x + y*y. "
    "ConditionalWeights: on a listed domain with a natural weighting, the weighting restricted to a "
    "record gives an event the weight of the courses meeting it and the record, its whole the record's "
    "weight, and two records in turn are their conjunction in either order; shares compared by "
    "cross-multiplication obey Bayes's rule as a ratio identity; a generative model's posterior share is "
    "the prior weight times the likelihood weight over their sum, a prior weight being the prior share "
    "where every hypothesis's likelihood weights have one total; shares of independent parts and of step "
    "events over courses of independent steps multiply; on Typicality's courses a level standing m above "
    "a need, raised q by a one and lowered p by a zero, reaches the need at some step within n steps on "
    "courses weighing, times m*m, at most n*p*q*(p + q)^n, and given a record of the earliest k steps "
    "leaving it m' above the need without having reached it, on a share at most n*p*q over m'*m'. "
    "BalancedRuin: on unit steps of equal weight, in counts, the courses never reaching the need from "
    "a margin are as many as those ending in a band of twice the margin, the stopped level keeps its "
    "mean, and once the horizon exceeds the square of twice r times the margin fewer than one course "
    "in r never reaches the need; under weights p and q the share reaching it is at most q over p to "
    "the power of the margin. "
    "KeptAllAlong: on the generation walk of a passing on, a holding read as kept where the level has "
    "never fallen more than h below the founder's is lost on a share at most the fall weight over the "
    "rise weight to the power h plus one at every horizon, and at or below the tie of the two weights "
    "it is lost on a share tending to one, while the endpoint laws do not see it. "
    "PooledDraws: bearers drawing independently and splitting their total after every step keep the "
    "mean, defer ruin without escaping it, gain nothing from copied draws, and with two or more "
    "bearers, both outcomes weighted and two distinct positive factors raise the typical growth "
    "strictly above a lone bearer's, which can turn its sign; a finite-alphabet typical order is "
    "proved on the way. "
    "Situations: with each step of a law taken in as many situations as its natural weight, the "
    "law whose moves are the situations is determined and takes exactly the steps of positive "
    "weight; summing any reading of the courses over the finer courses of n steps is summing it "
    "over the courses, each times its weight composed along it, so the finer courses number the "
    "sum over histories; on two values with p and q situations a step, there are (p + q)^n finer "
    "courses, a course is taken by its weight of them, and those whose course deviates by at "
    "least d number, times d, at most n*p*q*(p + q)^n; for any listed values with natural weights "
    "read through any event, the sum over the courses equals Typicality's with the event's weight "
    "and the rest's, so the deviation and exponential bounds count situations for every event; "
    "the finer courses taking a course number its weight times how often it is listed, its weight "
    "where every move and configuration is listed once; in any weights, steps weighing the sum over "
    "their situations are counted by them, and a signed transfer is the pair of the numbers of "
    "finer courses composing to adding and to subtracting. "
    "Where a move has two situations, no law from the move alone is right on both. "
    "Weightings: over a finite listing, a course widens another exactly when every weighting positive on "
    "every item weighs it higher; inclusion never lowers a weighted count; a course admitting an item the "
    "other does not is weighed higher by some positive weighting, so a mixed comparison is decided both "
    "ways; a weight of zero on what a course adds ties it with what it includes; one weight for every item "
    "ranks by number; for any class of orders from the positive weightings up to every order increasing in "
    "admission (priority to the worse off and lexical priority among them), what every order of the class ranks higher is exactly "
    "widening, and a mixed comparison is decided both ways within it; on a web, where admission is decided and what either level path admits is listed, "
    "widening is what every positive weighting ranks higher, and a path not admitting what another admits "
    "neither widens nor keeps it; from each standpoint's presupposition about its own continuation and "
    "standpoint-invariance, what is forced is exactly the centers' continuation, unrestricted exactly "
    "where every formation is a center; a standpoint's own presupposition forces exactly its closure; the "
    "presupposition along every relation of a family is significance over the union of closures, implied "
    "by it along being related at all, which in Chain says more; in Clearing, with the clearer the only "
    "center, the clearer's part retains at the centers and loses the dweller under the condition. "
    "Held de se, as a property each standpoint ascribes to itself, the presupposition gives each center "
    "its own closure, standpoint-invariant exactly where the closures agree and the condition exactly where "
    "each is the whole; standpoint-invariance is holding one shared content, and held de dicto the step "
    "forces the union of the closures, which a web admits exactly by admitting it; invariant grades give "
    "invariant standing and rank alike, invariant standing does not give invariant grades; a strictly "
    "increasing transform of the steps of continuation admitted ranks every widening higher, one strictly "
    "concave up to a bound ranks higher a one-step transfer to a lower level, and a transform rising no "
    "further from a threshold ties levels at or above it. "
    "Boundaries: with the formations as standpoints and each one's own region its closure under a "
    "relation of the unfolding, sig is the only evaluative parameter supplied, the own region is the "
    "least boundary, every event is held by its formation, living significance is self-significance "
    "with standpoint neutrality along any relation, the own events along the empty relation, the "
    "feeding closure along feeding, and every premise holds under the continuation condition; "
    "along a relation a boundary of a formation is a region holding it that is closed "
    "under the relation, the closure the least and the whole the greatest, and the only one where "
    "everything lies within the closure; a claim about a drawn region is super-true when it holds "
    "of every admissible boundary, sub-true when of some, and boundary-invariant when, holding of "
    "one, it holds of every other, super-truth being invariant sub-truth and invariance "
    "determinacy; what lies within every boundary is the closure, and everything lies within "
    "some; that the continuation of everything within the region has significance from a "
    "standpoint is, super-true, significance over the union of the admissible boundaries and so "
    "the continuation condition wherever the whole is admissible, along any relation alike, and, sub-true along a "
    "relation, significance over the closure, the center's own along the empty relation and the "
    "continuation condition at that standpoint along the total one; significance bounded by each center's closure "
    "is the significance of what lies within the self however drawn and the least making every "
    "presupposition sub-true, so route (b) and the continuation condition are one presupposition at narrow and at "
    "wide scope; with every formation within some admissible boundary of every center, the "
    "presupposition sub-true and invariant at every standpoint gives the continuation condition, and where the whole "
    "is admissible the continuation condition is exactly that; there invariance is the conditional from the "
    "presupposition to the continuation condition at that standpoint and, given the presupposition, the continuation condition "
    "there, and where some continuation lacks significance an invariant presupposition is nowhere "
    "sub-true; with the presupposition at every standpoint and every formation within some "
    "center's closure, invariance across boundaries is equivalent to significance agreeing across "
    "standpoints, the two coming apart without it; standpoints then retain alike and living significance holds at "
    "the level of claims; sub-truth along the total relation gives it along sharing a condition, "
    "which gives it along affecting and being affected, being affected giving it along feeding; "
    "sub-true along a relation holding affecting, the presupposition gives the continuation condition's "
    "comparisons on every part whose members lie within the center's closure, with no invariance; "
    "where each center's system is the whole the continuation condition is exactly the presupposition sub-true "
    "along sharing at every standpoint, one common condition sufficing; in the clearer's web, with "
    "nothing significant the presupposition is invariant and the continuation condition fails, with significance "
    "bounded by feeding closures it is sub-true but neither invariant nor standpoint-invariant, "
    "and with only the feeding closure admissible it is sub-true and invariant while the dweller "
    "lies within no admissible boundary of the clearer; the clearer's own presupposition drawn "
    "along sharing a condition, or super-true, gives that its part loses the dweller, while drawn "
    "at its feeding closure it is met by a significance under which the part retains. Covering, "
    "sub-truth and invariance are hypotheses; no ethical premise is used. "
    "ConveyanceBoundaries: the World's cut of a valuation is the grammar's not going out along the valuation's "
    "relation, by definition, so a region closed under the relation is a cut and a cut is closed where membership "
    "is stable; conveyance's relation is symmetric, so along it nothing goes out of a region exactly where nothing "
    "comes in; under balance and dissipation, read with one kind of relatum, with no repetition, decided "
    "equality and enclosure around a family from some step on, where something takes from the family at "
    "arbitrarily late steps, the region of the family's events is no boundary of any event's self along "
    "conveyance, and not every member's event has its closure along conveyance within the family; in the "
    "clearing, with no such premise, the resource's region is no boundary along conveyance nor along living on. "
    "BalanceRegions: adjacency among the listed relata is a symmetric relation of the grammar, and a family, a "
    "Bool test, that a Bool relation closes is exactly a region closed under that adjacency, one not gone out of "
    "along it and one not come into, through the grammar's laws; over relata listed without repetition, with "
    "decided equality, transfers along the relation that balance a step exist exactly where the total is "
    "conserved on every region not gone out of along that adjacency, and on a web at every step likewise; "
    "each closure under that adjacency, the grammar's «所闭», is decided as a test by a counting bound, and "
    "the transfers exist exactly where the total is conserved on the closure of each listed relatum, and "
    "exactly where the levels, read as units on their relata, pair one to one, before with after, under "
    "the closure; at the unit grain a pairing under the closure of a symmetric relation whose closure a "
    "test decides is the count kept on each closure, a case of the count law of a class. "
    "Relevance: on the level paths of a web the continuation condition is living significance over "
    "admission, an extension over admission is a widening, and under the condition widening is "
    "retaining and adding, so the three read one predicate; the stepwise reading is the living of "
    "the stepwise valuation; read from significance, positive relevance is realized living content whose "
    "continuation has significance from every standpoint; under the continuation condition living significance holds on every frame "
    "for every reading of living, and this relevance is the least satisfying living significance, exactly the "
    "realized living content; on a frame whose claims are formations at steps, each realized "
    "somewhere, as on the level paths of every web, the continuation condition holds exactly when living significance holds with "
    "every claim living and positive relevance read as significance; where everything has "
    "significance, securing ground with bare significance is securing any new content, so A read "
    "with bare significance supplies a reason for every response with access yielding new "
    "content, living or not, and read on living content one for every response securing new "
    "living content, a witness separating the two; with A read on living content the universal "
    "reason follows from living significance at the level of claims, and so from the continuation condition, with no seed, "
    "neutrality or connection premise; a level path nowhere lower includes the other and is "
    "never ranked below by retaining and adding; the possibility reading of courses includes a "
    "formation where the course's levels admit it, every active formation of a dependent course "
    "included, and under the continuation condition extension under it is retaining and adding what has "
    "significance on the law's web; under it the course without a formation drawing beyond "
    "renewal extends the course with it in every law of the family, restraint extends overdraw "
    "in the two-part family and with a third formation, and sharing extends winning by "
    "consumption, while the malignant formation's first event is included, as the stepwise "
    "reading includes it and the whole-run reading withholds it; a formation drawing within "
    "renewal adds no possibility, neither course then extending the other under it, while both "
    "readings of living rank its presence higher, sharing being an instance. The continuation condition enters "
    "only as a hypothesis. "
    "SignificanceStatements: the significance rows stated on the root, each proved through its row, rows 5 and 7 "
    "on their own carrier and rows 1, 8 and 9 specialized at the own-closure reading, a restatement and not a "
    "derivation: on the level paths of a web, at that reading, "
    "the continuation condition is that everything lies on every center's line under the one of a relation and "
    "holds exactly when living significance does over admission; an extension with every claim counted is the "
    "grammar's widening of what the paths admit; for every reading of living the order ranking by that widening "
    "meets C, and ranking courses by it is taken, not derived from the grammar; where nothing lies outside, widening is retaining and adding within one's own line; and these read "
    "one predicate, admission; on an acyclic relation the condition forces every center to coincide. "
    "Instances: the core's living significance, C, D, secured ground and relational living are by definition those of "
    "the existing modules, the core's whole-run reading of courses is the relational inventory of "
    "RenewalComparison with the same undisturbed levels, and J1/J2 on configurations is "
    "PracticalJudgment.Better; "
    "seed-edge closures and evaluator chains are reachability on the edge process, and the "
    "core's closure under a relation is the seed-edge closure from one seed; a "
    "frame's reachable configurations form a joint-continuation space whose bundles step-preserving "
    "maps carry and lifting summaries reflect; robust responses, guarantees, live steps and evidence "
    "narrowing by a rule list are common responses, one-step completion, enabledness and After on a "
    "pure observation; the functional articulation of a situation is exactly the deterministic case "
    "of the articulation under L, and the lifted comparison, reason, survival and continual-improvement "
    "results hold on every frame. A countermodel shows that L is substantive: a response with one "
    "better and one worse outcome is comparable in neither direction. Under the continuation condition living significance holds "
    "for every inventory with positive relevance read from significance, the core's relevance on "
    "a frame's inventory, so a new realization of a generative extension, contingent new content "
    "and the universal address of positioned articulation follow from the continuation condition."
)


# Every constant of the given modules, generated ones, private declarations and unnamed
# instances included, with the axioms it uses: run once on the core closure and once on the
# bridge modules (whose imports may use axioms; only the bridge modules' own constants count).
# The environment's constants are listed once and sorted by module, each module's in the list's
# order, so the messages are those of a pass over the whole list for each module in turn (GT2:
# byte for byte on the core closure's 386 modules, in 27 s where the pass per module took 90 s).
ENVIRONMENT_AUDIT = """import Lean
{imports}
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let modules : Array Name := #[{modules}]
  let mut position : Std.HashMap Nat Nat := {{}}
  for i in [0:modules.size] do
    let m := modules[i]!
    let some index := env.getModuleIdx? m | throwError m!"no module {{m}}"
    position := position.insert index.toNat i
  let mut found : Array (Array Name) := Array.replicate modules.size #[]
  for (n, _) in env.constants.map₁.toList do
    if let some index := env.getModuleIdxFor? n then
      if let some i := position[index.toNat]? then
        found := found.modify i (·.push n)
  for i in [0:modules.size] do
    let names := found[i]!
    for n in names do
      let axioms ← liftCoreM <| Lean.collectAxioms n
      if axioms.size > 0 then logInfo m!"AXIOMS {{n}} {{axioms.toList}}"
    logInfo m!"CONSTANTS {{modules[i]!}} {{names.size}}"
"""


# Directories holding retained runs, frozen copies and development attempts.
ARCHIVE = re.compile(r"(-checks|-runs|-history|-development|verification.*)$"
                     r"|^(checks|runs|sources|revalidation|retained.*|history|archive.*)$")


def module_index(lean_root=None, here=None):
    if lean_root is None:
        lean_root = LEAN_ROOT
    here_dir = here if here is not None else (HERE if lean_root == LEAN_ROOT else lean_root / "becoming")
    index = {}
    for root, dirs, files in os.walk(lean_root):
        root_path = Path(root)
        dirs[:] = sorted(
            d for d in dirs
            if not d.startswith(".") and d != "__pycache__" and not ARCHIVE.search(d)
        )
        for fname in sorted(files):
            if not fname.endswith(".lean"):
                continue
            path = root_path / fname
            name = ".".join(path.relative_to(here_dir).with_suffix("").parts) if here_dir in path.parents else path.stem
            index.setdefault(name, []).append(path)
            if here_dir not in path.parents:
                for package in reversed(path.relative_to(lean_root).parents):
                    folder = lean_root / package
                    if package.name and folder.with_suffix(".lean").is_file():
                        dotted = ".".join(path.relative_to(folder.parent).with_suffix("").parts)
                        index.setdefault(dotted, []).append(path)
                        break
    return index


def source_file(name):
    """Where a module sits in the compile directory: `Becoming.Frame` → `Becoming/Frame.lean`."""
    return name.replace(".", "/") + ".lean"


def imports_of(data):
    """The modules a source imports, `Std` aside, each text parsed once in a run."""
    return list(_imports(bytes(data)))


@functools.lru_cache(maxsize=None)
def _imports(data):
    code = audit_support.code_only(data.decode())
    return tuple(m.strip() for m in re.findall(r"^import\s+(.+)$", code, re.M) if m.strip() != "Std")


def ring_direction(index, core=CORE, instances=INSTANCES, applications=APPLICATIONS):
    """Imports that cross the ring the wrong way: a core module (the root aside) importing a ring
    module, or an instance importing an application."""
    ring = list(instances) + list(applications)
    core_set = set(core)
    wrong = []
    for name in list(core) + list(instances):
        if name == "Becoming":
            continue
        outside = ring if name in core_set else applications
        wrong += [(name, d) for d in imports_of(index[name][0].read_bytes()) if d in outside]
    return wrong


class VerificationError(RuntimeError):
    """Explicit -O-safe verification failure (never stripped under python3 -O)."""


def _require(condition, detail):
    if not condition:
        raise VerificationError(str(detail))


def closure(index, roots=CHECKED):
    order, seen = [], set()

    def visit(name, stack):
        _require(name not in stack, ("import cycle", stack + [name]))
        if name in seen:
            return
        paths = index.get(name, [])
        _require(len(paths) == 1, ("module must resolve exactly once", name, [str(p) for p in paths]))
        for dependency in imports_of(paths[0].read_bytes()):
            visit(dependency, stack + [name])
        seen.add(name)
        order.append(name)

    for name in roots:
        visit(name, [])
    return order


def parse_lakefile_libs(lakefile_path=LEAN_ROOT / "lakefile.toml"):
    """Parse `[[lean_lib]]` blocks from `lakefile.toml` without third-party TOML libs."""
    if not lakefile_path.is_file():
        raise VerificationError(f"missing lakefile.toml: {lakefile_path}")
    try:
        raw = lakefile_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise VerificationError(f"failed to read lakefile.toml ({lakefile_path}): {exc}") from exc
    libs = {}
    for block in raw.split("[[lean_lib]]")[1:]:
        name_m = re.search(r'(?m)^name\s*=\s*"([^"]+)"', block)
        src_m = re.search(r'(?m)^srcDir\s*=\s*"([^"]+)"', block)
        roots_m = re.search(r'(?s)roots\s*=\s*\[(.*?)\]', block)
        globs_m = re.search(r'(?s)globs\s*=\s*\[(.*?)\]', block)
        if name_m:
            libs[name_m.group(1)] = {
                "srcDir": src_m.group(1) if src_m else ".",
                "roots": re.findall(r'"([^"]+)"', roots_m.group(1)) if roots_m else [],
                "globs": re.findall(r'"([^"]+)"', globs_m.group(1)) if globs_m else [],
            }
    if not libs:
        raise VerificationError(f"no [[lean_lib]] entries found in {lakefile_path}")
    return libs


def load_lean_architecture(arch_path=LEAN_ROOT / "lean-architecture.json"):
    if not arch_path.is_file():
        raise VerificationError(f"missing lean-architecture.json: {arch_path}")
    try:
        data = json.loads(arch_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        raise VerificationError(f"failed to parse lean-architecture.json ({arch_path}): {exc}") from exc
    if not isinstance(data, dict):
        raise VerificationError(f"lean-architecture.json must decode to a JSON object: {arch_path}")
    return data


def discover_tamper_tests(becoming_dir=HERE):
    """Dynamically discover tamper/Rule-9 verification test suites beside `check_becoming.py`."""
    return sorted(
        p for p in becoming_dir.glob("test_*.py")
        if "tamper" in p.name or "rule9" in p.name
    )


def discover_spine_graph(index, lean_root=None):
    """Derive foundation, L0 kernel, core, and ring modules dynamically from `lakefile.toml`,
    `lean-architecture.json`, and `Becoming.lean` imports without static fallbacks."""
    if lean_root is None:
        lean_root = LEAN_ROOT
    libs = parse_lakefile_libs(lean_root / "lakefile.toml")
    arch = load_lean_architecture(lean_root / "lean-architecture.json")

    layers = arch.get("layers")
    l1_layer = layers.get("L1-discrete") if isinstance(layers, dict) else None
    l1_libs = l1_layer.get("lake_libs") if isinstance(l1_layer, dict) else None
    if not isinstance(l1_libs, list) or not l1_libs:
        raise VerificationError(
            f"lean-architecture.json missing layers['L1-discrete'].lake_libs in {lean_root}"
        )
    kernel_entry = libs.get("BecomingKernel")
    kernel_roots = kernel_entry.get("roots") if isinstance(kernel_entry, dict) else None
    if not isinstance(kernel_roots, list) or not kernel_roots:
        raise VerificationError(f"lakefile.toml missing BecomingKernel roots in {lean_root}")
    missing_kernel = [r for r in kernel_roots if r not in index]
    if missing_kernel:
        raise VerificationError(f"BecomingKernel roots missing from module index: {missing_kernel}")
    kernel = closure(index, kernel_roots)

    becoming_entry = libs.get("Becoming")
    becoming_roots = becoming_entry.get("roots") if isinstance(becoming_entry, dict) else None
    if not isinstance(becoming_roots, list) or not becoming_roots:
        raise VerificationError(f"lakefile.toml missing Becoming roots in {lean_root}")
    missing_becoming = [r for r in becoming_roots if r not in index]
    if missing_becoming:
        raise VerificationError(f"Becoming roots missing from module index: {missing_becoming}")
    full_closure = closure(index, becoming_roots)
    becoming_imports = imports_of(index[becoming_roots[0]][0].read_bytes())

    full_closure_set = set(full_closure)
    foundation = [
        lib for lib in l1_libs
        if lib not in {"Becoming", "BecomingKernel", "BecomingSpine"} and lib in full_closure_set
    ]
    if not foundation:
        raise VerificationError(
            f"lean-architecture.json layers['L1-discrete'].lake_libs yielded no foundation modules in {lean_root}"
        )

    foundation_set = set(foundation)
    instances = [m for m in INSTANCES if m in full_closure]
    applications = [m for m in APPLICATIONS if m in full_closure]
    ring = instances + applications
    ring_set = set(ring)

    core = [m for m in full_closure if m not in foundation_set and m not in ring_set]
    spine = core + ring + list(BRIDGE)
    pure = foundation + core + ring
    checked = spine + list(PERIPHERY_JOINS)
    tamper_dir = HERE if lean_root == LEAN_ROOT else (lean_root / "becoming")

    return {
        "lakefile_libs": sorted(libs),
        "foundation": foundation,
        "kernel": kernel,
        "core": core,
        "instances": instances,
        "applications": applications,
        "ring": ring,
        "bridge": list(BRIDGE),
        "spine": spine,
        "periphery_joins": list(PERIPHERY_JOINS),
        "checked": checked,
        "pure": pure,
        "full_closure": full_closure,
        "becoming_imports": becoming_imports,
        "tamper_tests": discover_tamper_tests(tamper_dir),
        "static_core_matches_dynamic": set(core) == set(CORE),
        "arch_mismatches": check_architecture_consistency(kernel, core, full_closure, arch),
    }


def check_architecture_consistency(kernel, core, full_closure, arch):
    """Verify optional count and kernel fields in `lean-architecture.json` against the live spine graph."""
    mismatches = []
    layers = arch.get("layers") if isinstance(arch, dict) else None
    l0 = layers.get("L0-kernel") if isinstance(layers, dict) else None
    l1 = layers.get("L1-discrete") if isinstance(layers, dict) else None
    arch_kernel = arch.get("kernel_modules") if isinstance(arch, dict) else None
    if isinstance(arch_kernel, list) and set(arch_kernel) != set(kernel):
        mismatches.append(f"kernel_modules mismatch: arch={len(arch_kernel)} vs discovered={len(kernel)}")
    if isinstance(l0, dict) and l0.get("module_count") is not None and l0.get("module_count") != len(kernel):
        mismatches.append(f"L0-kernel module_count={l0.get('module_count')} != {len(kernel)}")
    if isinstance(l1, dict):
        if l1.get("closure_count") is not None and l1.get("closure_count") != len(full_closure):
            mismatches.append(f"L1-discrete closure_count={l1.get('closure_count')} != {len(full_closure)}")
        if l1.get("core_count") is not None and l1.get("core_count") != len(core):
            mismatches.append(f"L1-discrete core_count={l1.get('core_count')} != {len(core)}")
    return mismatches


def run_tamper_tests(tamper_files):
    """Run discovered core tamper suites under `-B -O`."""
    results = []
    for tf in tamper_files:
        proc = subprocess.run(
            [sys.executable, "-B", "-O", str(tf)],
            cwd=str(tf.parent),
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        _require(proc.returncode == 0, ("core tamper suite failed", tf.name, proc.stdout))
        results.append({"suite": str(tf.relative_to(LEAN_ROOT)), "returncode": proc.returncode})
    return results


# Lean steps that passed, kept outside the repository so that every worktree shares them.
CACHE = Path(os.environ.get("BECOMING_LEAN_CACHE") or Path.home() / ".cache" / "becoming-lean")
FRESH = os.environ.get("BECOMING_FRESH") == "1"
# Seconds allowed for each Lean run; a heavily loaded machine may need more.
TIMEOUT = int(os.environ.get("LEAN_TIMEOUT", "600"))
# Imports supplied by the toolchain or the pinned Mathlib; the step's context names them.
EXTERNAL_ROOTS = {"Init", "Std", "Lean", "Mathlib"}


def step_key(context, label, data, keys):
    """A Lean step's key: the toolchain context, the runner (`RUNNER`, the code that builds,
    runs and keeps a step), the step, the bytes it reads and the keys of the modules it
    imports, so a module's key covers its whole import closure, and a change to what a step
    runs changes every key. No source in the closure reads files at compile time."""
    imported = []
    for name in imports_of(data):
        if name not in keys:
            _require(name.split(".")[0] in EXTERNAL_ROOTS, ("import without a key", label, name))
        imported.append(keys.get(name, name))
    h = hashlib.sha256()
    for part in [*context, "runner " + RUNNER, label, data, *imported]:
        part = part if isinstance(part, bytes) else str(part).encode()
        h.update(len(part).to_bytes(8, "big") + part)
    return h.hexdigest()


def module_keys(context, sources, order):
    """Keys of modules compiled in `order`, each after the modules it imports."""
    keys = {}
    for name in order:
        keys[name] = step_key(context, "compile " + name, sources[name], keys)
    return keys


def reuse(key, outputs, runner=None):
    """For a step that passed with this key: restore its outputs and return its log and
    the run it came from. Otherwise None. With `runner`, only an entry that runner wrote
    counts, so a step another tool ran with its own code under the same key is not taken."""
    if FRESH:
        return None
    try:
        entry = json.loads((CACHE / (key + ".json")).read_text())
        if runner is not None and entry.get("runner") != runner:
            return None
        blobs = [(CACHE / key / path.name).read_bytes() for path in outputs]
        if [audit_support.digest(blob) for blob in blobs] != entry["outputs"]:
            return None
    except (OSError, ValueError, KeyError):
        return None
    for path, blob in zip(outputs, blobs):
        path.write_bytes(blob)
    return entry["log"], entry["run"]


def store(key, outputs, log, run, seconds=None, runner=None):
    """Keep a passed step for later runs, with the seconds it took and the runner that ran it. The
    cache only saves work, so a failed write is ignored."""
    def write(path, data):
        temporary = path.with_name(f".{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
        temporary.write_bytes(data)
        os.replace(temporary, path)

    try:
        blobs = [path.read_bytes() for path in outputs]
        if outputs:
            (CACHE / key).mkdir(parents=True, exist_ok=True)
        CACHE.mkdir(parents=True, exist_ok=True)
        for path, blob in zip(outputs, blobs):
            write(CACHE / key / path.name, blob)
        entry = {"run": run, "log": log, "outputs": [audit_support.digest(blob) for blob in blobs]}
        if seconds is not None:
            entry["seconds"] = seconds
        if runner is not None:
            entry["runner"] = runner
        write(CACHE / (key + ".json"), json.dumps(entry, ensure_ascii=False).encode())
    except OSError:
        pass


LOCKS = CACHE / "locks"
# Set when a step of a run fails or the run is interrupted, so that steps still waiting for a lock or a
# slot start no Lean; `run_graph` clears it as it starts.
STOP = threading.Event()


def try_flock(handle):
    """Take the lock of an open file without waiting: True when taken, False when another holds it, None
    when the file system cannot lock."""
    try:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return True
    except BlockingIOError:
        return False
    except OSError:
        return None


def wait_for(take, what, stale=None, beat=None, note_every=300):
    """Call `take` until it returns True (held), calling `beat` between tries and noting on stderr every
    `note_every` seconds that the wait goes on. Raises once the run has stopped. Returns False when
    `stale()` says that what holds it has shown no sign of life for longer than a step may take, so the
    step goes on without it (a lock only saves work)."""
    started, pause, noted = time.monotonic(), 0.02, 0
    while not take():
        if STOP.is_set():
            raise RuntimeError("the run stopped while a step waited for " + what)
        if stale and stale():
            print(f"{what}: its holder has shown no sign of life for longer than a step may take; "
                  "going on without it", file=sys.stderr)
            return False
        waited = time.monotonic() - started
        if waited >= noted + note_every:
            noted += note_every
            print(f"still waiting for {what} after {int(waited)} s", file=sys.stderr)
        if beat:
            beat()
        time.sleep(pause)
        pause = min(2 * pause, 0.25)
    return True


@contextmanager
def step_lock(key, quiet=120):
    """The lock of a step's key, held while the step runs and is stored, so a run wanting the same
    step meanwhile waits and then finds it in the cache. It yields `beat`, which touches the lock's
    file: the holder beats while it waits for a slot and while Lean runs, at least every ten seconds,
    and a run waiting for the lock goes on without it only when the file has not been touched for
    `quiet` seconds (a holder stopped or gone, not a slow one). The lock's file is removed before the lock is released, and a run that then
    holds the removed file takes the lock again. Without a writable cache, or on a file system that
    cannot lock, the step runs without the lock: the lock only saves work."""
    path, handle = LOCKS / (key + ".lock"), None

    def stale():
        try:
            return time.time() - os.stat(path).st_mtime > quiet
        except OSError:
            return False

    while True:
        try:
            LOCKS.mkdir(parents=True, exist_ok=True)
            handle = open(path, "a")
        except OSError:
            handle = None
            break
        state = []
        try:
            waited = wait_for(lambda: state.append(try_flock(handle)) or state[-1] is not False,
                              "the lock of step " + key, stale=stale)
        except BaseException:
            handle.close()
            raise
        if not waited or state[-1] is None:
            handle.close()
            handle = None
            break
        try:
            if os.stat(path).st_ino == os.fstat(handle.fileno()).st_ino:
                break
        except OSError:
            pass
        handle.close()

    def beat():
        if handle:
            try:
                os.utime(path)
            except OSError:
                pass

    beat()
    try:
        yield beat
    finally:
        if handle:
            try:
                os.unlink(path)
            except OSError:
                pass
            handle.close()


def _system_ram_gib():
    """Physical RAM in GiB on this host, or None if unavailable."""
    try:
        if sys.platform == "darwin":
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True, timeout=5).strip()
            return max(1, int(out) // (1024 ** 3))
        if hasattr(os, "sysconf"):
            pages = os.sysconf("SC_PHYS_PAGES")
            page_size = os.sysconf("SC_PAGE_SIZE")
            if pages > 0 and page_size > 0:
                return max(1, (pages * page_size) // (1024 ** 3))
    except (OSError, ValueError, subprocess.SubprocessError):
        pass
    return None


def _default_lean_slots():
    """Default machine-wide heavy (Mathlib) Lean process cap: bounded by both CPU cores and ~6 GiB/slot RAM."""
    given = os.environ.get("BECOMING_LEAN_SLOTS")
    if given:
        return max(1, int(given))
    cpus = os.cpu_count() or 2
    ram_gib = _system_ram_gib()
    if ram_gib is not None:
        return max(1, min(cpus, max(2, ram_gib // 6)))
    return max(1, cpus)


def _default_light_lean_slots(cpus=None):
    """Default lightweight (`Init`-only, non-Mathlib) Lean slot cap so fast modules never queue behind Mathlib."""
    given = os.environ.get("BECOMING_LIGHT_LEAN_SLOTS")
    if given:
        return max(1, int(given))
    c = cpus or os.cpu_count() or 2
    return max(2, min(4, c // 3))


def _default_lean_threads(slots=None, cpus=None):
    """Default per-process `-j` worker threads: up to 4 under Solo (1 heavy slot) to use idle cores without duplicating Mathlib RAM."""
    given = os.environ.get("BECOMING_LEAN_THREADS")
    if given:
        return max(1, int(given))
    s = max(1, int(slots if slots is not None else _default_lean_slots()))
    c = cpus or os.cpu_count() or 2
    if s == 1:
        return max(2, min(4, c // 3))
    return max(1, min(2, c // s))


SLOTS = CACHE / "slots"
# Lean processes run at once by this checker, check_fallible_inquiry.py and scratch_build.py, in every
# worktree sharing the cache (`BECOMING_LEAN_SLOTS`, plus `BECOMING_LIGHT_LEAN_SLOTS` for Init-only builds).
LEAN_SLOTS = _default_lean_slots()
LIGHT_LEAN_SLOTS = _default_light_lean_slots()
LEAN_THREADS = _default_lean_threads(LEAN_SLOTS)


@contextmanager
def lean_slot(beat=None, lane="heavy"):
    """One of the machine's Lean slots (`heavy` for Mathlib or `light` for Init-only builds), held while a Lean
    process runs so concurrent sessions share cores without starving lightweight checks behind heavy ones."""
    try:
        SLOTS.mkdir(parents=True, exist_ok=True)
    except OSError:
        yield
        return
    if lane == "light":
        cap = LIGHT_LEAN_SLOTS
        prefix = "lean-light"
        label = "a light Lean slot"
    else:
        cap = LEAN_SLOTS
        prefix = "lean"
        label = "a Lean slot"
    start, held = threading.get_ident() % cap, []

    def take():
        for i in range(cap):
            try:
                handle = open(SLOTS / f"{prefix}-{(start + i) % cap}.lock", "a")
            except OSError:
                return True
            state = try_flock(handle)
            if state:
                held.append(handle)
                return True
            handle.close()
            if state is None:
                return True
        return False

    wait_for(take, label, beat=beat)
    try:
        yield
    finally:
        for handle in held:
            handle.close()


# A Lean step's outcome: its log, the run it was restored from (None for a step that ran), and for a
# step that ran its exit code, whether it passed (exit 0, no error or warning) and its seconds.
Outcome = namedtuple("Outcome", "output reused_from returncode passed seconds")


def lean_step(command, step, base, origin=None, timeout=TIMEOUT, before=None):
    """One step of a plan (`lean_plan`), in its directory below `base`: restored from the cache when
    this runner kept a step with its key, else run in one of the machine's Lean slots (its timeout
    starting once it has one), its driver written first, and stored with `origin` as its run and this
    runner as its writer when it passes. A keyed step not in the cache runs under its key's lock,
    beating while it waits for a slot and while Lean runs, and is looked up again once the lock is held.
    `before` is called just before Lean starts."""
    where = base / step.where
    paths = [where / output for output in step.outputs]
    found = reuse(step.key, paths, RUNNER) if step.key else None
    if found:
        return Outcome(found[0], found[1], 0, True, None)
    with step_lock(step.key) if step.key else nullcontext(lambda: None) as beat:
        found = reuse(step.key, paths, RUNNER) if step.key else None
        if found:
            return Outcome(found[0], found[1], 0, True, None)
        with lean_slot(beat):
            if STOP.is_set():
                raise RuntimeError("the run stopped before this step started")
            if step.driver:
                (where / step.driver).write_text(step.text)
            if before:
                before()
            started = time.perf_counter()
            returncode, output = run_lean(command + step.args, where, timeout, beat)
            seconds = round(time.perf_counter() - started, 3)
        passed = returncode == 0 and not re.search(r"\b(?:error|warning):", output)
        if step.key and passed:
            store(step.key, paths, output, origin, seconds, RUNNER)
        return Outcome(output, None, returncode, passed, seconds)


def with_lean_threads(command):
    """Bound per-process Lean worker threads (`-j`) unless already specified or not a Lean compile."""
    cmd = list(command)
    if not cmd or Path(str(cmd[0])).name != "lean":
        return cmd
    rest = [str(a) for a in cmd[1:]]
    if "--version" in rest or any(a.startswith("-j") for a in rest):
        return cmd
    pos = 2 if len(cmd) > 1 and str(cmd[1]).startswith("+") else 1
    cmd.insert(pos, f"-j{LEAN_THREADS}")
    return cmd


def run_lean(command, where, timeout, beat, every=10):
    """Lean in `where` as `subprocess.run` with `timeout` runs it (killed and `TimeoutExpired` raised at
    the timeout, killed on any other exception), calling `beat` every `every` seconds while it runs.
    Returns the exit code and the output, standard error merged."""
    cmd = with_lean_threads(command)
    with subprocess.Popen(cmd, cwd=where, env={**os.environ, "LEAN_PATH": str(where)}, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as process:
        started = time.monotonic()
        try:
            while True:
                left = timeout - (time.monotonic() - started)
                try:
                    output, _ = process.communicate(timeout=max(0.01, min(every, left)))
                    return process.returncode, output
                except subprocess.TimeoutExpired:
                    if time.monotonic() - started >= timeout:
                        raise subprocess.TimeoutExpired(cmd, timeout)
                    beat()
        except BaseException:
            process.kill()
            raise


# Lean steps run at once (`BECOMING_JOBS`); 1 runs them one at a time.
JOBS = max(1, int(os.environ.get("BECOMING_JOBS") or min(LEAN_SLOTS, max(1, (os.cpu_count() or 2) // 2))))


def run_graph(tasks, jobs=JOBS):
    """Run `tasks` (name → (names it needs, action)) on `jobs` threads, each once every task
    it needs has finished; return the actions' results by name. A step waits only for the
    steps whose outputs it reads, so the outcome is the one-at-a-time outcome. Among ready
    tasks, the one with the longest chain of tasks waiting on it goes first. After a failure
    no task starts, and a running task still waiting for a step's lock or a Lean slot stops; the first
    failure is raised once the running tasks end."""
    waiting_on = {name: [] for name in tasks}
    for name, (needs, _) in tasks.items():
        for need in needs:
            waiting_on[need].append(name)
    depth = {}

    def chain(name):
        if name not in depth:
            depth[name] = 1 + max((chain(after) for after in waiting_on[name]), default=0)
        return depth[name]

    for name in tasks:
        chain(name)
    rank = {name: i for i, name in enumerate(tasks)}
    results, waiting, running, failure = {}, set(tasks), {}, None
    STOP.clear()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        try:
            while running or (waiting and failure is None):
                if failure is None:
                    ready = sorted((name for name in waiting if all(n in results for n in tasks[name][0])),
                                   key=lambda name: (-depth[name], rank[name]))
                    for name in ready[:jobs - len(running)]:
                        waiting.discard(name)
                        running[pool.submit(tasks[name][1])] = name
                if not running:
                    break
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in sorted(done, key=lambda f: rank[running[f]]):
                    name = running.pop(future)
                    try:
                        results[name] = future.result()
                    except Exception as error:
                        failure = failure or error
                        STOP.set()
        except BaseException:
            # Interrupted: steps still waiting for a lock or a slot start no Lean.
            STOP.set()
            raise
    if failure is not None:
        raise failure
    _require(not waiting, ("tasks whose needs never finished", sorted(waiting)))
    return results


def in_serial_order(steps, logs):
    """Order a receipt's `ran`, `reused` and `keys` as a one-at-a-time run lists them."""
    position = {log: i for i, log in enumerate(logs)}
    place = lambda log: (position.get(log, len(logs)), log)  # noqa: E731
    steps["ran"] = sorted(steps["ran"], key=place)
    for part in ("reused", "keys", "seconds"):
        if part in steps:
            steps[part] = {log: steps[part][log] for log in sorted(steps[part], key=place)}


# One Lean step of a run: its task, the tasks whose outputs it reads, Lean's arguments, its log, the
# directory below the run's own it runs in, its key, the files it writes and, for a driver, its file and text.
Step = namedtuple("Step", "task needs args log where key outputs driver text")


def lean_plan(context, sources, keys, registry, order, audited=(), signed=(), prelude=(), extra=()):
    """The Lean steps of a run in the order a one-at-a-time run takes them, and the files each of its
    directories holds. Each module of `order` is compiled; each of `audited` has its declarations'
    axioms printed (`registry`) and each of `signed` its theorems' statements; the drivers `extra`
    (task, file, text) follow; then each module of `prelude`, closed under its imports, is compiled
    again in `prelude-only` with the foundation's `import Std` line removed. A step's key comes from its
    inputs, so a compile from the prelude whose bytes and imports are its module's has its module's key:
    it is the same step, held once in the cache. The checker and `scratch_build.py` both take their steps
    from here, so a step a scratch build ran is the checker's step."""
    def needs(data, prefix="compile "):
        return [prefix + name for name in imports_of(data) if name in keys]

    def driver(task, file, text):
        return Step(task, needs(text.encode()), [file], file[:-5] + ".log", "",
                    step_key(context, file, text.encode(), keys), [], file, text)

    def compile_step(task, name, data, log, where, key):
        olean = source_file(name)[:-5] + ".olean"
        return Step(task, needs(data, task.split(" ")[0] + " "), ["-o", olean, source_file(name)], log, where,
                    key, [olean], None, None)

    audited, signed = set(audited), set(signed)
    steps, files = [], {"": {source_file(name): sources[name] for name in order}}
    for name in order:
        flat = name.replace(".", "")
        steps.append(compile_step("compile " + name, name, sources[name], name + ".log", "", keys[name]))
        if name in audited:
            steps.append(driver("audit " + name, flat + "AxiomAudit.lean", "import " + name + "\n" + "\n".join(
                "#print axioms " + item["name"] for item in registry[name]) + "\n"))
        if name in signed:
            steps.append(driver("signatures " + name, flat + "Signatures.lean", "import " + name + "\n" + "\n".join(
                "#check @" + item["name"] for item in registry[name] if item["kind"] == "theorem") + "\n"))
    steps += [driver(task, file, text) for task, file, text in extra]
    stripped = {name: re.sub(r"^import Std\n", "", sources[name].decode(), flags=re.M).encode() for name in prelude}
    bare_keys = module_keys(context, stripped, prelude)
    files["prelude-only"] = {source_file(name): stripped[name] for name in prelude}
    for name in prelude:
        steps.append(compile_step("prelude " + name, name, stripped[name], name + ".PreludeOnly.log", "prelude-only",
                                  bare_keys[name]))
    return steps, files


def write_files(base, files):
    """Write a plan's files (`lean_plan`: directory → path → bytes) below `base`, each one not
    already there with those bytes."""
    for where, contents in files.items():
        for relative, data in contents.items():
            target = base / where / relative
            if not target.is_file() or target.read_bytes() != data:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)


def held_in_main(files):
    """The commit `main` names, and which of `files` (path → bytes) it holds byte for byte
    at the same path. A held file needs no copy in a run folder. Without git, `main` or a
    SHA-1 object store, nothing is held and every file is copied."""
    try:
        def git(*args, cwd=HERE):
            return subprocess.check_output(["git", *args], cwd=cwd, stderr=subprocess.DEVNULL)
        top = Path(git("rev-parse", "--show-toplevel").decode().strip())
        if git("rev-parse", "--show-object-format").decode().strip() != "sha1":
            return None, set()
        commit = git("rev-parse", "--verify", "main^{commit}").decode().strip()
        relative = {str(path.resolve().relative_to(top)): path for path in files}
        listing = git("ls-tree", "-z", commit, "--", *relative, cwd=top)
    except (OSError, ValueError, subprocess.CalledProcessError):
        return None, set()
    blobs = {}
    for entry in listing.split(b"\0"):
        if entry:
            meta, path = entry.split(b"\t", 1)
            blobs[path.decode()] = meta.split()[2].decode()
    held = {path for name, path in relative.items()
            if blobs.get(name) == hashlib.sha1(b"blob %d\0" % len(files[path]) + files[path]).hexdigest()}
    return commit, held


def passed_receipts(exclude=(RECEIPT, RETAINED), include_snapshots=False):
    """The passed receipts under the Lean root, by path relative to it, parsed: a JSON object
    whose `status` is "passed" or whose `passed` is true. `exclude` names the receipt files
    and run folders left out: by default this checker's own. By default, disposable snapshot
    archives (`*-checks/`, `verification-history/`, `verification-runs/`) are pruned so named
    receipts stay compact and never accumulate quadratic historical path lists."""
    exclude = [Path(p).resolve() for p in exclude]
    receipts = []
    for root, dirs, files in os.walk(LEAN_ROOT):
        root_path = Path(root)
        kept_dirs = []
        for d in sorted(dirs):
            if d in {".lake", ".git", "__pycache__"} or d.startswith("."):
                continue
            if not include_snapshots and (
                d.endswith("-checks") or d in {"verification-history", "verification-runs"}
            ):
                continue
            resolved_dir = (root_path / d).resolve()
            if any(resolved_dir == p or p in resolved_dir.parents for p in exclude):
                continue
            kept_dirs.append(d)
        dirs[:] = kept_dirs
        for fname in sorted(files):
            if not fname.endswith(".json"):
                continue
            path = root_path / fname
            resolved = path.resolve()
            if any(resolved == p or p in resolved.parents for p in exclude):
                continue
            text = path.read_text(errors="replace")
            if '"passed"' not in text:
                continue
            try:
                data = json.loads(text)
            except ValueError:
                continue
            if isinstance(data, dict) and (data.get("status") == "passed" or data.get("passed") is True):
                receipts.append((str(path.relative_to(LEAN_ROOT)), data))
    return receipts


# Keys under which a receipt records a source's bytes, and entry fields naming the source.
HASH_FIELDS = ("source_sha256", "sha256")
NAME_FIELDS = ("module", "name", "source", "path")


def binds(data, name, path, digest):
    """Whether a receipt maps this module to these bytes: a `source_sha256` (or `sha256`)
    entry keyed by the module's name or path, under a key of sources or modules; or an entry
    whose `source_sha256` (or `sha256`) is the digest and whose module, name, source or path
    field names the module. Copies of files a run kept (`artifact_sha256`) do not count."""
    relative = str(path.relative_to(LEAN_ROOT))

    def names(value):
        return isinstance(value, str) and (
            value in (name, path.name, path.stem, relative) or value.endswith("/" + relative))

    def hashed(value):
        return value == digest or (isinstance(value, dict) and any(value.get(f) == digest for f in HASH_FIELDS))

    def walk(value, under):
        if isinstance(value, list):
            return any(walk(item, under) for item in value)
        if not isinstance(value, dict):
            return False
        if any(value.get(f) == digest for f in HASH_FIELDS) and any(names(value.get(f)) for f in NAME_FIELDS):
            return True
        keyed = under is not None and "artifact" not in under and ("source" in under or "module" in under)
        for key, item in value.items():
            if keyed and names(key) and hashed(item):
                return True
            if walk(item, key):
                return True
        return False

    return walk(data, None)


def bindings(data):
    """Every (digest → names) a receipt maps, gathered in one walk: the pairs `binds` looks for, an
    entry's hash with each of its name fields, and under a key of sources or modules (not of
    artifacts) a key with its hash. `binds(data, name, path, digest)` is true exactly when some name
    the result gives for `digest` names the module."""
    found = {}

    def add(digest, value):
        if isinstance(digest, str) and isinstance(value, str):
            found.setdefault(digest, set()).add(value)

    def walk(value, under):
        if isinstance(value, list):
            for item in value:
                walk(item, under)
            return
        if not isinstance(value, dict):
            return
        for h in HASH_FIELDS:
            for f in NAME_FIELDS:
                add(value.get(h), value.get(f))
        keyed = under is not None and "artifact" not in under and ("source" in under or "module" in under)
        for key, item in value.items():
            if keyed:
                for digest in [item] + ([item.get(h) for h in HASH_FIELDS] if isinstance(item, dict) else []):
                    add(digest, key)
            walk(item, key)

    walk(data, None)
    return found


_BINDINGS = {}


def receipts_for(name, path, digest, receipts):
    """The passed receipts (from `passed_receipts`) that map this module to these bytes, as `binds`
    finds them; each receipt's bindings are gathered once (`bindings`), not walked again per module."""
    relative = str(path.relative_to(LEAN_ROOT))

    def names(value):
        return value in (name, path.name, path.stem, relative) or value.endswith("/" + relative)

    found = []
    for where, data in receipts:
        kept = _BINDINGS.get(id(data))
        if kept is None or kept[0] is not data:
            kept = _BINDINGS[id(data)] = (data, bindings(data))
        if any(names(value) for value in kept[1].get(digest, ())):
            found.append(where)
    return sorted(found)


# The Lean binary: `LEAN` if set; else `elan which lean` run in this folder, whose
# `lean-toolchain` names the toolchain; else elan's default toolchain path.
_TC_FILE = LEAN_ROOT / "lean-toolchain"
TOOLCHAIN = _TC_FILE.read_text(encoding="utf-8").strip() if _TC_FILE.is_file() else "leanprover/lean4:v4.30.0-rc2"
_TC_DIR = TOOLCHAIN.replace("/", "--").replace(":", "---")
DEFAULT_LEAN = Path.home() / ".elan/toolchains" / _TC_DIR / "bin/lean"


def resolve_lean(folder=HERE, toolchain=None, default=DEFAULT_LEAN):
    """The command that runs Lean, the binary it runs and how it was found. The binary's
    sha256, not its path, enters the step keys, so each way finds the same cached steps."""
    toolchain = toolchain or TOOLCHAIN
    given = os.environ.get("LEAN")
    if given:
        binary = Path(given).expanduser().resolve()
        return [str(binary)], binary, "LEAN"
    elan = shutil.which("elan") or str(Path.home() / ".elan/bin/elan")
    try:
        found = subprocess.run([elan, "which", "lean"], cwd=folder, text=True, timeout=120,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
        binary = Path(found.stdout.strip()).resolve() if found.returncode == 0 and found.stdout.strip() else None
        if binary and binary.is_file():
            return [str(binary)], binary, "elan which lean"
    except (OSError, subprocess.SubprocessError):
        pass
    return [str(Path.home() / ".elan/bin/lean"), "+" + toolchain], default, "default path"


# `BECOMING_OUT=<dir>`: the run folder and the receipt go to that directory, not the repository.
# Without `BECOMING_OUT`, disposable run folders default outside Git under `CACHE / "runs" / <name>`
# so working checkouts are never polluted by `*-checks/` snapshots (pass `BECOMING_IN_TREE_RUNS=1`
# only for explicit legacy compatibility tests).
OUT = Path(os.environ["BECOMING_OUT"]).expanduser().resolve() if os.environ.get("BECOMING_OUT") else None
IN_TREE_RUNS = os.environ.get("BECOMING_IN_TREE_RUNS") == "1"


def output_paths(receipt, retained):
    """Where this run writes its receipt and disposable run folder: external cache by default."""
    if OUT:
        return (OUT / receipt.name, OUT / retained.name)
    if IN_TREE_RUNS:
        return (receipt, retained)
    return (receipt, CACHE / "runs" / retained.name)


def publish_receipt(receipt_path, retained_dir, receipt):
    """Always persist `verification.json` inside `retained_dir`; atomically promote `receipt_path`
    ONLY when `status == 'passed'` so failed/interrupted runs never clobber the last passing receipt."""
    serialized = json.dumps(receipt, indent=2, ensure_ascii=False) + "\n"
    (retained_dir / "verification.json").write_text(serialized, encoding="utf-8")
    if receipt.get("status") == "passed":
        receipt_path.parent.mkdir(parents=True, exist_ok=True)
        tmp = receipt_path.with_name(f".{receipt_path.name}.{os.getpid()}.tmp")
        tmp.write_text(serialized, encoding="utf-8")
        os.replace(tmp, receipt_path)


def shown(path):
    """A run folder as the receipt names it: relative to this folder where inside it."""
    return str(path.relative_to(HERE)) if HERE in path.parents else str(path)


# Words of exchange in a declaration name (the list of tools/research/style.py, MARKET_EN, as
# words). A structural name says what a relation does. A spine name containing one is reported,
# not failed; names in MARKET_ALLOWED are scientific terms and keep their words.
MARKET_WORDS = {"cost", "costs", "costly", "costing", "charge", "charges", "charged", "charging", "budget",
                "budgets", "budgeted", "pay", "pays", "paying", "payment", "payments", "paid", "price",
                "prices", "priced", "pricing", "spend", "spends", "spending", "spent", "accounting", "credit",
                "credits", "credited", "crediting", "fee", "fees", "profit", "profits", "profitable", "fund",
                "funds", "funded", "funding"}
MARKET_ALLOWED = {
    "Becoming.price": "the counting form of Price's equation",
    "Becoming.Oscillation.charge": "an oscillator's stored level, in the physical sense",
    "Becoming.Oscillation.charge_even": "an oscillator's stored level, in the physical sense",
    "Becoming.Oscillation.charge_odd": "an oscillator's stored level, in the physical sense",
}


def name_words(full):
    """The lower-case words of a Lean name: split at dots, underscores, primes and camel case."""
    return [w.lower() for part in re.split(r"[._']", full)
            for w in re.findall(r"[A-Z]?[a-z]+|[A-Z]+(?![a-z])|[0-9]+", part)]


def market_names(registry):
    """Spine declarations whose names contain a word of exchange, outside MARKET_ALLOWED."""
    return {item["name"]: sorted(set(name_words(item["name"])) & MARKET_WORDS)
            for name in SPINE for item in registry.get(name, [])
            if item["name"] not in MARKET_ALLOWED and set(name_words(item["name"])) & MARKET_WORDS}


def scanned(data):
    """The shared scanner's reading of a module (`declarations`, `private`, `unnamed_instances`)."""
    # A root module only imports and documents; it declares nothing.
    if not re.sub(r"^import .+$", "", audit_support.code_only(data.decode()), flags=re.M).strip():
        return {"declarations": [], "private": [], "unnamed_instances": []}
    # The inherited scanner accepts only Std/GenerativeCore imports; it reads a copy
    # with imports replaced. Compilation uses the unchanged bytes.
    return audit_support.scan(re.sub(r"^import .+$", "import Std", data.decode(), flags=re.M))


def declarations(data):
    """The declarations of a module that are audited by name."""
    return scanned(data)["declarations"]


CONTROLS = """import Becoming
open Becoming Generative Generative.InquirySufficiency

-- The full premise set is consistent: the model satisfies seed, both neutralities and connection.
example : (Model.valuation Model.linked (fun _ _ => True)).Grounds :=
  ((Model.valuation Model.linked (fun _ _ => True)).significant_iff
    (Model.linked_connected _) .evaluator (c₀ := .self) trivial).mp (fun _ _ _ => trivial)

-- The headline theorem has a nonvacuous instance: one step forms a new living claim.
def grow : Frame Bool Unit Unit := ⟨⟨fun s _ t => s = false ∧ t = true⟩, fun s _ => s = true⟩
def everyone : Valuation Model.Who Unit :=
  ⟨fun _ => True, fun _ _ => True, fun _ _ => True, fun _ _ => True⟩
def zero : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩
def sense0 : Bool → Unit → Bool → Fin 2 := fun _ _ _ => zero
def respondOnce : Unit → List Unit := fun _ => [()]
def believed : Bool → Prop := fun s => s = false
def access : Model.Who → Policy Unit Unit 2 → Prop := fun _ _ => True
def nothingBefore : Bool → Unit → Prop := fun _ _ => False

/-- The least reason satisfying A. -/
def routeReason (p : Model.Who) (r : Policy Unit Unit 2) : Prop :=
  access p r ∧ SecuresNewContent (Scope grow.P sense0 respondOnce believed) nothingBefore
    (fun _ c => everyone.sig p c) r

theorem grow_sound :
    Sound grow.P (fun _ _ _ => True) (Novel grow everyone.living nothingBefore)
      sense0 respondOnce (.respond ()) believed :=
  ⟨⟨false, rfl⟩, fun s held => by
    cases held
    exact ⟨⟨true, rfl, rfl⟩, fun t step => ⟨trivial, by
      cases step.2
      exact ⟨(), trivial, rfl, id⟩⟩⟩⟩

theorem grow_reason : ∀ p, access p (.respond ()) → routeReason p (.respond ()) :=
  universal_reason grow everyone nothingBefore access routeReason
    ⟨⟨.evaluator, (), trivial, trivial⟩, fun ⟨_, _, _⟩ _ _ _ => trivial,
      fun ⟨_, _, _⟩ _ _ => trivial⟩
    (fun _ _ _ _ => Reach.refl _ _)
    (fun ⟨_, _⟩ available secured => ⟨available, secured⟩)
    (.respond ()) grow_sound

-- The continuation instance is nonvacuous: a reached configuration realizes the living claim.
example : Jointly grow (Reach grow.P false) (fun _ => True) :=
  ⟨true, Reach.of_step (a := ()) ⟨rfl, rfl⟩, fun _ _ => rfl⟩

-- The common-condition discharge is nonvacuous: in `Renewable`, every formation participates.
example : (Renewable.conditions.valuation Renewable.withinRenewal (fun (_ : Unit) _ => True)
    (fun _ _ => True)).Connected :=
  Renewable.conditions.connected_of_common Renewable.withinRenewal _ _ ()
    (fun e _ => match e with
      | (.focal, _) => Or.inr trivial
      | (.sustaining, _) => Or.inl trivial)

-- The stepwise discharge is nonvacuous: its first event is living in the escalating run.
example : ((Renewable.conditions.dependence.along Renewable.escalating).valuation
    (fun (_ : Unit) _ => True) (fun _ _ => True)).Connected ∧
    ((Renewable.conditions.dependence.along Renewable.escalating).valuation
      (fun (_ : Unit) _ => True) (fun _ _ => True)).living (.focal, 0) :=
  ⟨Web.connected_of_common _ _ _ ()
    (fun e _ => match e with
      | (.focal, _) => Or.inr trivial
      | (.sustaining, _) => Or.inl trivial),
   ⟨trivial, Renewable.stepwise_includes_before_escalation.2.1.not_undermining⟩⟩
"""


def code_digest(functions):
    """The sha256 of the functions' code read as tokens, with comments, docstrings and line breaks
    inside brackets left out but statements and blocks kept, so that only a change to what the
    code does changes it, the same under any Python."""
    parts = []
    for function in functions:
        source = textwrap.dedent(inspect.getsource(inspect.unwrap(function)))
        docstrings = set()
        for node in ast.walk(ast.parse(source)):
            if (isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) and node.body
                    and isinstance(node.body[0], ast.Expr) and isinstance(node.body[0].value, ast.Constant)
                    and isinstance(node.body[0].value.value, str)):
                # By where it starts: indentation, where ast's byte columns and tokenize's character columns agree.
                docstrings.add((node.body[0].lineno, node.body[0].col_offset))
        lines = source.splitlines(True)
        marks = {tokenize.NEWLINE: ";", tokenize.INDENT: "{", tokenize.DEDENT: "}"}
        # From Python 3.12 an f-string is several tokens; it is read whole, as earlier Pythons read it.
        opens, closes = getattr(tokenize, "FSTRING_START", None), getattr(tokenize, "FSTRING_END", None)
        tokens, depth, begun, after_docstring = [], 0, None, False
        for token in tokenize.generate_tokens(io.StringIO("".join(lines)).readline):
            if after_docstring:
                # The rest of the docstring's statement: its comments and its end of line.
                if token.type in (tokenize.COMMENT, tokenize.NL):
                    continue
                after_docstring = False
                if token.type == tokenize.NEWLINE:
                    continue
            if token.type == opens:
                depth, begun = depth + 1, begun if depth else token.start
            elif token.type == closes:
                depth -= 1
                if not depth:
                    (row, column), (end_row, end_column) = begun, token.end
                    text = "".join(lines[row - 1:end_row])
                    tokens.append(text[column:len(text) - len(lines[end_row - 1]) + end_column])
            elif not depth and token.type == tokenize.STRING and token.start in docstrings:
                after_docstring = True
            elif not depth and token.type not in (tokenize.COMMENT, tokenize.NL, tokenize.ENDMARKER):
                tokens.append(marks.get(token.type, token.string))
        parts.append(function.__name__ + " " + " ".join(tokens))
    return hashlib.sha256("\n".join(parts).encode()).hexdigest()


# What runs a step and keeps its result: how the Lean command is found, how a step's arguments,
# drivers and files are made and written, how it runs and how its outputs are kept and restored. Each
# step's key holds this digest (`step_key`), so a change to any of it changes every key, and each entry
# `lean_step` keeps names it, so the steps this runner reuses are steps it ran: an entry another tool
# stored under the same key with its own code is not taken. The rest of the checker (what a receipt
# reports, the locks and slots) is not in it.
RUNNER_FUNCTIONS = (_require, resolve_lean, source_file, imports_of, _imports, step_key, module_keys, reuse, store,
                    lean_plan, write_files, lean_step, with_lean_threads, run_lean)
RUNNER = code_digest(RUNNER_FUNCTIONS)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Dynamic Lake + Becoming.lean core spine checker.")
    parser.add_argument("--with-tampers", action="store_true",
                        help="Also run discovered core tamper/Rule-9 suites beside check_becoming.py.")
    parser.add_argument("--discover-only", action="store_true",
                        help="Print the dynamically discovered module graph and tamper suites without running Lean.")
    args = parser.parse_args(argv)

    index = module_index()
    graph = discover_spine_graph(index)
    foundation = graph["foundation"]
    kernel = graph["kernel"]
    core = graph["core"]
    instances = graph["instances"]
    applications = graph["applications"]
    ring = graph["ring"]
    bridge = graph["bridge"]
    spine = graph["spine"]
    periphery_joins = graph["periphery_joins"]
    checked = graph["checked"]
    pure = graph["pure"]

    if args.discover_only:
        print(json.dumps({
            "discovery": "dynamic-lakefile-and-becoming-lean",
            "lakefile_libs_count": len(graph["lakefile_libs"]),
            "foundation_modules": foundation,
            "kernel_modules": sorted(kernel),
            "core_count": len(core),
            "instances_count": len(instances),
            "applications_count": len(applications),
            "closure_count": len(graph["full_closure"]),
            "becoming_imports_count": len(graph["becoming_imports"]),
            "superseded_count": len(SUPERSEDED),
            "tamper_suites": [str(p.relative_to(LEAN_ROOT)) for p in graph["tamper_tests"]],
            "static_core_matches_dynamic": graph["static_core_matches_dynamic"],
            "arch_consistent": not graph["arch_mismatches"],
            "arch_mismatches": graph["arch_mismatches"],
        }, indent=2))
        return 0

    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    receipt_path, runs = output_paths(RECEIPT, RETAINED)
    retained = runs / stamp
    retained.mkdir(parents=True, exist_ok=False)
    order = closure(index, checked)
    core_closure = closure(index, core)
    paths = {name: index[name][0] for name in order}
    sources = {name: paths[name].read_bytes() for name in order}
    helper_paths = [Path(__file__).resolve(), LEAN_ROOT / "audit_support.py"]
    helpers = {p.name: p.read_bytes() for p in helper_paths}
    commit, held = held_in_main({**{p: helpers[p.name] for p in helper_paths},
                                 **{paths[name]: sources[name] for name in order}})
    copied = {p.name: helpers[p.name] for p in helper_paths if p not in held}
    copied.update({name + ".lean": sources[name] for name in order if paths[name] not in held})
    for name, data in copied.items():
        (retained / name).write_bytes(data)
    receipt = {
        "status": "checking", "utc": stamp, "toolchain": TOOLCHAIN,
        "module_discovery": "dynamic-lakefile-and-becoming-lean",
        "retained_run": shown(retained),
        "spine_modules": spine,
        "kernel_modules": sorted(kernel),
        "core_modules": core, "foundation_modules": foundation, "bridge_modules": bridge,
        "instance_modules": instances, "application_modules": applications,
        "periphery_join_modules": periphery_joins,
        "core_closure": core_closure,
        "compile_order": order,
        "source_paths": {name: str(paths[name].relative_to(LEAN_ROOT)) for name in order},
        "source_sha256": {name: audit_support.digest(data) for name, data in sources.items()},
        "checker_sha256": {name: audit_support.digest(data) for name, data in helpers.items()},
        "runner_sha256": RUNNER,
        # Files main holds byte for byte are named by this commit; the rest are copied here.
        "source_commit": {"main": commit, "copied": sorted(copied)},
        "scope": SCOPE,
    }
    # A reused step passed in the named run with the same binary and identical inputs; its log
    # stays in the cache under its key. Drivers and logs of the steps that ran are kept here.
    steps = receipt["lean_steps"] = {"cache": str(CACHE), "fresh": FRESH, "ran": [], "reused": {}, "keys": {},
                                     "seconds": {}}
    try:
        _require(not graph["arch_mismatches"], ("lean-architecture.json mismatch", graph["arch_mismatches"]))
        kernel_closure = closure(index, kernel)
        _require(sorted(kernel_closure) == sorted(kernel), ("L0 kernel imports outside KERNEL", kernel_closure))
        _require(sorted(core_closure) == sorted(pure), ("core imports outside the core", core_closure))
        overlap = set(core) & set(ring)
        _require(not overlap and len(set(ring)) == len(ring), ("overlapping or duplicate ring modules", sorted(overlap)))
        wrong = ring_direction(index, core=core, instances=instances, applications=applications)
        _require(not wrong, ("import against the ring's direction", wrong))
        # A superseded module stays out of the run, and the core modules said to state it are core.
        superseded = set(SUPERSEDED) & set(order)
        _require(not superseded, ("superseded module in the run", sorted(superseded)))
        for name, stated_by in SUPERSEDED.items():
            _require(len(index.get(name, [])) == 1, ("superseded module not found once", name))
            _require(stated_by and all(m in pure for m in stated_by), ("superseded module not stated by the core", name, stated_by))
        receipt["superseded_modules"] = {
            name: {"source_path": str(index[name][0].relative_to(LEAN_ROOT)),
                   "source_sha256": audit_support.digest(index[name][0].read_bytes()),
                   "stated_by": stated_by}
            for name, stated_by in SUPERSEDED.items()}
        inherited = [name for name in order if name not in checked]
        # A record of history, not a check: inherited modules are compiled and audited below.
        # A receipt counts where it maps the module to its current bytes and has passed.
        receipts = passed_receipts(exclude=(RECEIPT, RETAINED, receipt_path, runs))
        matches = {}
        for name in inherited:
            found = receipts_for(name, paths[name], receipt["source_sha256"][name], receipts)
            _require(found, ("inherited module has no passed receipt for its current bytes", name))
            matches[name] = found
        receipt["inherited_receipts"] = matches
        scans = {name: scanned(data) for name, data in sources.items()}
        registry = {name: scans[name]["declarations"] for name in order}
        # Private declarations and unnamed instances cannot be audited by name; in the core
        # closure and the bridge the environment audits cover every constant of the module.
        receipt["not_audited_by_name"] = {
            name: {"private": [item["name"] for item in scans[name]["private"]],
                   "unnamed_instance_lines": scans[name]["unnamed_instances"],
                   "covered_by": ("core environment audit" if name in core_closure
                                  else "bridge environment audit" if name in bridge
                                  else "none (periphery join)" if name in periphery_joins else "none (inherited)")}
            for name in order if scans[name]["private"] or scans[name]["unnamed_instances"]}
        receipt["market_names"] = market_names(registry)
        command, binary, found_by = resolve_lean()
        receipt["lean_binary_sha256"] = audit_support.digest(binary.read_bytes())
        receipt["lean_resolution"] = found_by
        context = [TOOLCHAIN, receipt["lean_binary_sha256"]]
        keys = module_keys(context, sources, order)
        origin = {"utc": stamp, "retained": str(retained)}
        records = []
        with tempfile.TemporaryDirectory(prefix="becoming-spine-lean-") as scratch:
            work = Path(scratch)

            def run(step):
                if step.key:
                    steps["keys"][step.log] = step.key
                keep = (lambda: (retained / step.driver).write_text(step.text)) if step.driver else None
                outcome = lean_step(command, step, work, origin, before=keep)
                if outcome.reused_from:
                    steps["reused"][step.log] = outcome.reused_from
                    return outcome.output
                (retained / step.log).write_text(outcome.output)
                _require(outcome.passed, (step.log, outcome.returncode, outcome.output))
                steps["ran"].append(step.log)
                steps["seconds"][step.log] = outcome.seconds
                return outcome.output

            started = time.perf_counter()
            receipt["lean_version"] = run(Step("version", [], ["--version"], "version.log", "", None, [], None, None)).strip()
            expected_version = TOOLCHAIN.split(":")[-1].lstrip("v")
            _require(f"version {expected_version}," in receipt["lean_version"],
                     ("unexpected lean version", receipt["lean_version"], TOOLCHAIN))
            # Constants Lean generates are not source declarations; audit them as well, and the
            # bridge's own constants by the same driver: its imports may use axioms.
            extra = [("environment", "EnvironmentAudit.lean", ENVIRONMENT_AUDIT.format(
                imports="\n".join("import " + name for name in core_closure),
                modules=", ".join("`" + name for name in core_closure)))]
            if bridge:
                extra.append(("bridge environment", "BridgeEnvironmentAudit.lean", ENVIRONMENT_AUDIT.format(
                    imports="\n".join("import " + name for name in bridge),
                    modules=", ".join("`" + name for name in bridge))))
            extra.append(("controls", "Controls.lean", CONTROLS))
            # The core needs nothing beyond Lean's prelude: it is compiled again from the prelude alone.
            plan, files = lean_plan(context, sources, keys, registry, order, audited=order,
                                    signed=[name for name in order if name in checked], prelude=core_closure, extra=extra)
            write_files(work, files)
            # Each Lean step waits for the compiles of the modules it imports (run_graph);
            # `sequence` is the order of a one-at-a-time run, which the receipt keeps.
            tasks = {step.task: (step.needs, lambda step=step: run(step)) for step in plan}
            sequence = ["version.log"] + [step.log for step in plan]
            try:
                outputs = run_graph(tasks)
            finally:
                in_serial_order(steps, sequence)
                steps["wall_seconds"] = round(time.perf_counter() - started, 3)
            for name in order:
                output = outputs["audit " + name]
                dependencies = {}
                for item in registry[name]:
                    full = item["name"]
                    if "'" + full + "' does not depend on any axioms" in output:
                        axioms = []
                    else:
                        match = re.search(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^]]*)\]", output)
                        _require(match, ("missing axiom report", full, output))
                        axioms = [a.strip() for a in match[1].split(",") if a.strip()]
                    _require(set(axioms) <= {"propext", "Quot.sound", "Classical.choice"}, (full, axioms))
                    _require(name not in spine + pure or not axioms, (full, axioms))
                    dependencies[full] = axioms
                records.append({
                    "module": name, "spine": name in spine,
                    "layer": ("foundation" if name in foundation else "core" if name in core
                              else "instance" if name in instances else "application" if name in applications
                              else "bridge" if name in bridge
                              else "periphery join" if name in periphery_joins else "inherited"),
                    "theorems": sum(x["kind"] == "theorem" for x in registry[name]),
                    "declarations": registry[name], "axiom_dependencies": dependencies,
                    "kernel_checked": True,
                })
            def environment_audit(output, modules):
                """Every constant of `modules` has an empty axiom report, apart from generated
                injectivity lemmas (`injEq`) on `propext` that no source declaration is."""
                constants = {m: int(n) for m, n in re.findall(r"CONSTANTS (\S+) (\d+)", output)}
                _require(sorted(constants) == sorted(modules), ("incomplete environment audit", constants, modules))
                generated = {n: [a.strip() for a in axs.split(",") if a.strip()]
                             for n, axs in re.findall(r"AXIOMS (\S+) \[([^]]*)\]", output)}
                sources_named = {item["name"] for name in modules for item in registry[name]}
                for full, axioms in generated.items():
                    _require(full.endswith(".injEq") and axioms == ["propext"], (full, axioms))
                    _require(full not in sources_named, ("authored constant depends on axioms", full, axioms))
                return constants, generated

            constants, generated = environment_audit(outputs["environment"], core_closure)
            receipt["core_closure_constants"] = constants
            receipt["generated_axiom_dependencies"] = generated
            constants, generated = (environment_audit(outputs["bridge environment"], bridge)
                                    if bridge else ({}, {}))
            receipt["bridge_constants"] = constants
            receipt["bridge_generated_axiom_dependencies"] = generated
            receipt["core_compiles_from_prelude"] = True
            receipt["checked_application_examples"] = [
                {"claim": "the full premise set has a model", "kernel_checked": True, "counted_as_new_theorem": False},
                {"claim": "universal_reason has a nonvacuous instance on a one-step frame", "kernel_checked": True, "counted_as_new_theorem": False},
                {"claim": "a frame's continuation space has a reached configuration realizing a living claim", "kernel_checked": True, "counted_as_new_theorem": False},
                {"claim": "a run with a common condition is connected under the relational reading", "kernel_checked": True, "counted_as_new_theorem": False},
                {"claim": "the stepwise reading is connected by a common condition and includes a living event", "kernel_checked": True, "counted_as_new_theorem": False},
            ]
        tamper_results = run_tamper_tests(graph["tamper_tests"]) if args.with_tampers else []
        if args.with_tampers:
            receipt["tampers_checked"] = True
            receipt["tamper_suites"] = tamper_results
        receipt["source_unchanged_during_check"] = all(
            paths[name].read_bytes() == data for name, data in sources.items())
        _require(receipt["source_unchanged_during_check"], "Source changed; only snapshot checked")
        for name, data in copied.items():
            _require((retained / name).read_bytes() == data, ("retained copy changed", name))
        receipt["modules"] = records
        receipt["artifact_sha256"] = {
            p.name: audit_support.digest(p.read_bytes()) for p in sorted(retained.iterdir()) if p.is_file()
        }
        receipt["status"] = "passed"
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        raise
    finally:
        publish_receipt(receipt_path, retained, receipt)
    spine_records = [r for r in records if r["spine"]]
    print(json.dumps({
        "status": receipt["status"],
        "module_discovery": receipt["module_discovery"],
        "tampers_checked": bool(args.with_tampers),
        "tamper_suites": [t["suite"] for t in receipt.get("tamper_suites", [])],
        "core_closure": core_closure,
        "core_axioms": sorted({a for r in records if r["layer"] in ("foundation", "core", "instance", "application")
                               for aa in r["axiom_dependencies"].values() for a in aa}),
        "spine_theorems": {r["module"]: r["theorems"] for r in spine_records},
        "spine_declaration_audits": sum(len(r["declarations"]) for r in spine_records),
        "generated_with_axioms": len(receipt.get("generated_axiom_dependencies", {})),
        "bridge_constants": sum(receipt.get("bridge_constants", {}).values()),
        "bridge_generated_with_axioms": len(receipt.get("bridge_generated_axiom_dependencies", {})),
        "not_audited_by_name": {name: len(v["private"]) + len(v["unnamed_instance_lines"])
                                for name, v in receipt.get("not_audited_by_name", {}).items()},
        "inherited_modules": sum(r["layer"] == "inherited" for r in records),
        "superseded_modules": len(SUPERSEDED),
        "periphery_join_theorems": {r["module"]: r["theorems"] for r in records if r["layer"] == "periphery join"},
        "periphery_join_axioms": sorted({a for r in records if r["layer"] == "periphery join"
                                         for aa in r["axiom_dependencies"].values() for a in aa}),
        "inherited_axioms": sorted({a for r in records if r["layer"] == "inherited"
                                    for aa in r["axiom_dependencies"].values() for a in aa}),
        "market_names": receipt.get("market_names", {}),
        "lean_steps_run": len(steps["ran"]), "lean_steps_reused": len(steps["reused"]),
        "lean_wall_seconds": steps.get("wall_seconds"),
        "lean": receipt.get("lean_resolution"),
        "receipt": str(receipt_path),
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
