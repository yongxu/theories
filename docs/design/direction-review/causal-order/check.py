"""Compile and audit pure causal-order Lean modules (and optional labeled/history/formation/correction layers)."""
from collections.abc import Mapping
from pathlib import Path
import argparse
import os
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REVIEW_DIR = HERE.parent
FORMAL_DIR = HERE.parents[3] / "formal"
PROOF_AUDIT = REVIEW_DIR / "ProofAudit.lean"
REVISABLE_DIR = REVIEW_DIR / "revisable-learning"
LABELED_DIR = HERE / "labeled"
HISTORY_DIR = HERE / "history"
FORMATION_DIR = HERE / "formation"
CORRECTION_DIR = HERE / "correction"

CORE_BASE = ("Dao.Core.CausalPosetAndFeedback",)
CORE_LABELS = ("Dao.Core.Unfolding",)
CORE_UNIT = "Dao.Core.Unit"
CORE_CONTINUATION = "Dao.Core.Continuation"
CORE_HISTORY = (CORE_UNIT, CORE_CONTINUATION)
BASE = (
    "OrderBasis", "Presentation", "Reconstruction", "Exchange", "Identity",
    "Availability", "Reachable", "SquareEvents", "Paths", "HistoryTree", "EventMap",
    "Linearization",
)
BASE_WITHOUT_HISTORY_TREE = tuple(m for m in BASE if m != "HistoryTree")
PROCESS = ("ProcessOrder", "ProcessLanguage")
LABELED = ("Occurrences", "Comparison")

BRANCHING_WINDOW = ("BranchingWindow",)
HISTORY_INQUIRY = (
    "Inquiry", "Transformers", "Descent", "Matching", "Distinction",
    "FiniteTests", "UniformChoice", "Support", "Effects", "Derivation",
)
HISTORY_ORDER = (
    "Extension", "RecoverOrder", "OrderFiber", "OrderEvents", "FromQuestions",
    "LocalOrder", "Alternatives", "Origins", "SquareLift", "Detour", "BackwardSquare",
    "Rigidity", "Projection", "JointRefinement", "ExactQuotient",
)
HISTORY_BOUNDARY = (
    "Splice", "HistoryBoundary", "HistoryMerges", "Multiplicity", "HistoryQuotient",
)
HISTORY_BRIDGES = ("ExistingResults",)
HISTORY_GENERAL = (*HISTORY_INQUIRY, *HISTORY_ORDER, *HISTORY_BOUNDARY)
HISTORY = (*HISTORY_GENERAL, *HISTORY_BRIDGES)

FORMATION_BASE = ("Assembly",)
FORMATION_CONTEXT = (
    "Substitution", "FirstUse", "PortBoundary", "Realization", "Material", "Stock",
    "Novelty", "Depth", "Origin", "Offers", "Requirements", "Reuse", "Onset", "Impact",
    "Propagation", "Diagonal",
)
FORMATION_NETWORK = (
    "Network", "BranchAssignment", "SharedOrigin", "Wiring", "Components",
    "Consequence", "WiringIdentity", "Identification",
    "Catalogue", "OpenInputs", "Transfer", "Splicing",
)
FORMATION_JOINT = ("SharedSubstitution", "DiagonalGraph", "Unbounded")
FORMATION_LOCAL_IMPORTS = {
    "FiniteChoice": (),
    "FinitePart": ("Transfer", "OrderBasis", "WiringIdentity"),
    "FiniteRange": ("FinitePart", "Splicing", "Substitution"),
    "FirstLoss": ("FinitePart", "Novelty", "OrderBasis"),
    "Locality": ("FiniteChoice", "FiniteRange", "FirstLoss"),
    "InfiniteDemand": ("Unbounded", "FinitePart"),
    "TreeDiagram": ("Splicing", "SharedOrigin", "FiniteRange", "SharedSubstitution"),
    "FiniteImpact": ("TreeDiagram", "Impact", "FirstLoss"),
    "LastInputs": ("FirstLoss", "Splicing"),
    "JointTerminals": ("FirstLoss", "FiniteRange"),
    "RootedUse": ("DiagonalGraph", "TreeDiagram"),
    "SharpCut": ("Impact", "Propagation", "TreeDiagram", "FiniteImpact"),
    "UniformTests": ("Locality", "TreeDiagram"),
    "OnePort": ("FinitePart", "Unbounded"),
    "SmallDiagram": ("RootedUse", "FirstLoss"),
    "PortFork": ("SmallDiagram",),
    "FiniteUse": ("OnePort", "PortFork", "FiniteImpact"),
    "ExchangeClosure": ("Substitution", "OpenInputs"),
    "TreeCopies": ("TreeDiagram",),
    "TotalTrees": ("Wiring",),
    "PathTest": ("SharedSubstitution",),
    "WiringTest": ("TreeCopies", "TotalTrees", "ExchangeClosure"),
    "FixedDiagram": ("WiringTest", "PathTest", "FiniteImpact"),
    "CommonTest": ("FixedDiagram",),
    "FiniteMenu": ("CommonTest",),
    "UsePaths": ("TreeCopies",),
    "SourceRoot": ("FixedDiagram",),
    "SourceDescent": ("FixedDiagram", "UsePaths"),
    "RootedFit": ("CommonTest", "SourceRoot", "SourceDescent", "Identification"),
    "JointSources": ("Components", "OpenInputs"),
    "UseSets": ("CommonTest", "JointSources"),
    "After": ("UniformTests", "TreeCopies"),
    "Fold": ("Assembly",),
    "InfiniteIndex": (),
    "Height": ("Stock", "SharedSubstitution", "UniformTests", "OnePort"),
    "HeightBound": ("Height", "InfiniteIndex", "Fold"),
    "SupplyUpdate": ("Offers", "UniformTests", "Fold"),
    "SharedStep": ("After", "SupplyUpdate"),
    "JointSimulation": ("SupplyUpdate",),
    "JointSupply": ("JointSimulation",),
    "JointProduct": ("JointSupply",),
    "Frontier": ("JointSupply",),
    "RunSelection": ("Catalogue", "OpenInputs"),
    "CutSelection": ("Frontier", "JointProduct", "RunSelection"),
    "CutDemand": ("Frontier",),
    "NextWiring": ("Network",),
    "SourceChange": ("Offers",),
    "RedirectEffect": ("NextWiring", "SourceChange"),
    "GeneratedChange": ("RedirectEffect", "Catalogue"),
    "ChangeBoundary": ("GeneratedChange", "Height", "InfiniteIndex", "PortBoundary"),
    "JointChange": ("GeneratedChange",),
    "EnabledWiring": ("JointChange",),
}
FORMATION_LOCAL = tuple(FORMATION_LOCAL_IMPORTS)
FORMATION_BRIDGES = (
    "Resumption", "FormationOrder", "SharedHistory", "HistoryUse", "Retention", "Incremental",
    "CutOrder", "NextEvent", "CutExchange", "Openings", "OpeningPaths", "OpeningLimit",
    "JointSquare", "CutEvents", "OpeningUse", "FiniteWiring", "ValueClosure",
    "ClosureBoundary", "FiniteOpening", "InputCuts", "PriorChange",
    "RewiredCuts", "FinitePrior", "PortConflict", "JointFailure",
    "FiniteExtension", "FiniteObstruction",
    "ChainLifting", "OneSource", "OneSourceBoundary",
    "InfinitePast", "UnboundedPorts", "FiniteWitness", "FiniteCones",
    "Essential", "EarlierChoice", "Barrier", "EssentialValues", "BarrierValues",
    "EssentialLimit", "EssentialInputs", "JointNovelty", "EssentialBarrier",
    "InputWidth", "ActivityBeyond", "FiniteImage", "WidthWitness",
    "WidthBoundary", "SeedBoundary", "FreeValues", "EffectiveWidth",
    "FiniteHull", "FirstGain", "GainEnds", "AvailableInputs", "GainInputs",
    "GainOpening", "IndependentSupply", "FixedActivity", "ActivityOnset",
    "NestedGains", "NewActivities", "LimitActivation", "SharedValues",
    "WidthPool", "NeedsWidth", "DelayedInput", "LastStepBoundary",
    "PastFacts", "ActualGains",
    "SourceChoices", "PastTransfer", "ThroughGain",
    "JointPast", "SourcePattern", "SourceBoundary",
)
FORMATION = (
    *FORMATION_BASE, *FORMATION_CONTEXT, *FORMATION_NETWORK,
    *FORMATION_JOINT, *FORMATION_LOCAL, *FORMATION_BRIDGES,
)

CORRECTION_FORMATION_IMPORTS = {
    "Assembly": (),
    "Network": ("Assembly",),
    "Fold": FORMATION_LOCAL_IMPORTS["Fold"],
    "Wiring": ("Network",),
    "WiringIdentity": ("Wiring",),
    "Catalogue": ("Wiring",),
    "OpenInputs": ("Network",),
    "Transfer": ("Catalogue", "OpenInputs"),
    "FinitePart": FORMATION_LOCAL_IMPORTS["FinitePart"],
}
CORRECTION_IMPORTS = {
    "CausalMessages": ("Presentation", "Network", "Fold"),
    "ExpandHistory": ("Identity",),
    "FiniteMessages": ("CausalMessages",),
    "FixedPast": ("FinitePart",),
    "RepairExecution": ("Presentation",),
    "RequestWindow": ("RepairExecution", "Identity", "Availability"),
    "RequiredMoves": ("RepairExecution", "CausalMessages"),
    "AfterSwitch": ("FixedPast",),
    "AnonymousMessages": ("FiniteMessages", "BranchingWindow"),
    "CausalHeight": ("CausalMessages",),
    "ChangingThePast": ("AfterSwitch",),
    "EvidenceOrder": ("RequestWindow",),
    "FiniteStage": ("RepairExecution",),
    "HeightAndMessages": ("AnonymousMessages", "CausalHeight", "RepairExecution"),
    "LiveMessages": ("AnonymousMessages", "RequestWindow"),
    "OfferedProfiles": ("AnonymousMessages", "RequestWindow"),
    "Opportunity": ("RequestWindow",),
    "PreserveInputs": ("AnonymousMessages",),
    "ReactiveControl": ("RequestWindow",),
    "RepairTarget": ("RequiredMoves",),
    "SourceSwitch": ("LiveMessages",),
    "UncertainRead": ("ReactiveControl",),
    "AnonymousBound": ("AnonymousMessages",),
    "FrozenMessages": ("LiveMessages", "RepairTarget"),
    "LocalFeedback": ("LiveMessages", "ReactiveControl"),
    "Reopen": ("RequestWindow", "RepairTarget"),
    "RetainedRecord": ("SourceSwitch", "HeightAndMessages"),
    "RightToCorrect": ("Reopen",),
    "RobustControl": ("UncertainRead",),
    "EchoTest": ("FrozenMessages",),
    "ExclusiveChoice": ("LocalFeedback",),
    "FeedbackExecution": ("LocalFeedback",),
    "FiniteFeedback": ("AnonymousBound", "LocalFeedback"),
    "LongCommitment": ("ExclusiveChoice",),
    "OneRecovery": ("LongCommitment",),
    "PairedActions": ("ExclusiveChoice",),
    "Prevention": ("RightToCorrect",),
    "WithdrawAndRestore": ("PairedActions", "EvidenceOrder", "HeightAndMessages"),
    "Aftercare": ("OneRecovery", "PairedActions"),
    "DistinctionInUse": ("HeightAndMessages", "FiniteStage", "Prevention"),
    "FiniteRepair": ("Prevention", "AnonymousBound"),
    "FirstResponse": ("OneRecovery", "UncertainRead"),
    "LateObservation": ("WithdrawAndRestore",),
    "LossOfRight": ("Prevention",),
    "OpportunityTurn": ("Opportunity", "WithdrawAndRestore", "FirstResponse"),
    "ReopenAccess": ("Aftercare", "WithdrawAndRestore"),
    "ResponseTiming": ("FirstResponse", "LateObservation"),
    "Retrofit": ("RetainedRecord", "DistinctionInUse"),
    "ReviewRace": ("LongCommitment", "WithdrawAndRestore"),
    "SharedChoice": ("WithdrawAndRestore",),
    "SpareSignal": ("EchoTest", "Retrofit"),
    "UncertainRecovery": ("OneRecovery", "FirstResponse"),
    "WorkingRule": ("SharedChoice", "FeedbackExecution", "FiniteFeedback"),
    "AfterCommitment": ("Aftercare", "FirstResponse"),
    "BeforeChoice": ("Aftercare", "ResponseTiming"),
    "Commitment": ("LossOfRight",),
    "CommittedTurn": ("Aftercare", "ReviewRace"),
    "CorrectionGap": ("DistinctionInUse",),
    "CorrectionPath": ("CommittedTurn", "AfterCommitment"),
    "ExpansionSites": ("ExpandHistory", "SharedChoice"),
    "ExtraOpening": ("ExpansionSites", "ReopenAccess"),
    "FromChanges": ("Reconstruction", "WorkingRule", "ReviewRace"),
    "OutcomeSignals": ("ReopenAccess",),
    "PersistentChoice": ("SharedChoice", "LongCommitment"),
    "ReadingAge": ("Paths", "ResponseTiming"),
    "ReuseOutput": ("ExpansionSites",),
    "UnspentWindow": ("EvidenceOrder", "OneRecovery"),
    "ActualAccess": ("ExtraOpening", "CorrectionPath", "UnspentWindow"),
    "AuditWindow": ("CommittedTurn",),
    "ChainLag": ("ReadingAge",),
    "DelayLimit": ("ReadingAge", "UncertainRecovery", "OfferedProfiles"),
    "ExpansionSignals": ("ExpansionSites",),
    "ForcedNotice": ("ChainLag",),
    "MeasuredOpening": ("ActualAccess", "WorkingRule"),
    "OutputBus": ("ExtraOpening", "ExpansionSignals"),
    "RecordCost": ("AuditWindow",),
    "SignalEquations": ("ExpansionSignals",),
    "TrimBackground": ("FinitePart", "OutputBus", "PreserveInputs", "SignalEquations"),
    "TwoClocks": ("ForcedNotice",),
    "UnavailableMail": ("UncertainRead", "ForcedNotice"),
    "FourSignals": ("SignalEquations",),
    "MessageSeparation": ("RecordCost", "ActualAccess", "OutcomeSignals", "OutputBus"),
    "FiveSignals": ("FourSignals",),
    "FourNecessary": ("FourSignals", "ReuseOutput"),
    "IdentifyOutput": ("MessageSeparation", "SignalEquations"),
    "AlphabetSize": ("FourNecessary",),
    "EvidenceLeft": ("MeasuredOpening", "IdentifyOutput"),
    "FiveNecessary": ("TrimBackground", "MessageSeparation", "FourNecessary"),
    "DecisionCost": ("FiveNecessary",),
    "AfterDelivery": ("EvidenceLeft", "ChangingThePast"),
    "EffectiveRepair": ("FiveSignals", "FiveNecessary", "AfterDelivery", "AlphabetSize"),
    "MechanismLimits": ("AfterDelivery", "OpportunityTurn", "BeforeChoice"),
    "ForgetChoice": ("EffectiveRepair", "DecisionCost"),
    "Indispensable": ("Init",),
    "LeastObservation": ("Indispensable",),
    "MemoryLower": ("Init",),
    "OrderedReceipt": ("Init",),
    "Receiving": ("OrderBasis", "OrderedReceipt"),
    "ConsumedInput": ("AfterSwitch",),
    "Streaming": ("ReactiveControl",),
    "AlreadyRead": ("ConsumedInput",),
    "FirstReceipts": ("Streaming",),
    "LiveSources": ("FirstReceipts",),
    "LiveStream": ("Streaming",),
    "ReplayOrbit": ("FirstReceipts",),
    "StableColor": ("ReplayOrbit",),
    "VisibleChange": ("FirstReceipts",),
    "CountedReceipts": ("FirstReceipts",),
    "CoupledAction": ("FirstReceipts",),
    "FiniteReceipts": ("FirstReceipts",),
    "FutureColor": ("StableColor", "FiniteReceipts"),
    "HeightBudget": ("LiveSources", "CausalHeight", "ExclusiveChoice", "OfferedProfiles"),
    "LiveService": ("ReplayOrbit", "LiveSources"),
    "MemoryCriterion": ("Receiving", "RobustControl"),
    "MenuViability": ("LiveService",),
    "PadReceipts": ("CountedReceipts",),
    "PriorReplay": ("LiveService",),
    "ReplaySimulation": ("LiveService",),
    "AlignReceipts": ("PadReceipts",),
    "ChoiceByReceipts": ("PadReceipts", "OfferedProfiles", "LiveSources"),
    "CofinalPolicy": ("FutureColor", "ReplaySimulation"),
    "EffectClass": ("LiveService",),
    "FirstDecision": ("AlignReceipts", "LiveStream"),
    "FirstPolicy": ("ReplaySimulation",),
    "ForcedResponse": ("Streaming", "Aftercare"),
    "MenuCriterion": ("MenuViability", "FirstPolicy"),
    "ReceiptResponse": ("PriorReplay", "MenuViability", "FirstResponse"),
    "ReleaseCriterion": ("CoupledAction", "VisibleChange", "AlignReceipts"),
    "ResidualSwitch": ("ReleaseCriterion",),
    "RoutedStep": ("ReceiptResponse",),
    "ServiceWindow": ("Aftercare", "UncertainRead", "Indispensable"),
    "SettlementTree": ("FirstPolicy", "OneRecovery", "HistoryTree", "Reconstruction"),
    "SourceCriterion": ("LiveSources", "AlignReceipts"),
    "TreeHeight": ("SettlementTree", "CausalHeight"),
    "ExposedChoice": ("ServiceWindow",),
    "FinitePolicy": ("EffectClass", "FiniteReceipts", "MenuCriterion"),
    "ForcedMenus": ("MenuCriterion", "ChoiceByReceipts", "ForcedResponse"),
    "JoinedRun": ("ResidualSwitch", "LiveStream"),
    "JoinedSwitch": ("JoinedRun",),
    "OfferHeight": ("HeightBudget", "FinitePolicy", "ExclusiveChoice"),
    "OldReceipt": ("SettlementTree", "PriorReplay"),
    "ServiceNecessity": ("ServiceWindow",),
    "ServiceSufficiency": ("ServiceWindow",),
    "UnboundedOffers": ("TreeHeight", "OfferHeight"),
    "CommitmentRisk": ("ExposedChoice",),
    "CommonFinish": ("OldReceipt",),
    "FiniteAnswers": ("CofinalPolicy", "FinitePolicy"),
    "ReachableAnswers": ("FiniteAnswers",),
    "ServiceCriterion": ("ServiceNecessity", "ServiceSufficiency", "CorrectionPath"),
    "SettlementProgram": ("CommonFinish",),
    "StorageBound": ("Streaming", "LiveStream", "AuditWindow", "MemoryLower"),
    "UsableAfter": ("ServiceCriterion", "CommitmentRisk", "ConsumedInput"),
    "UsableReadings": ("ServiceCriterion", "LeastObservation"),
    "AfterEither": ("MeasuredOpening", "AuditWindow"),
    "PhysicalOrHidden": ("ServiceCriterion",),
    "ProgramService": ("SettlementProgram",),
    "StopAtMark": ("ProgramService",),
    "CountToMark": ("ProgramService",),
    "StoppingCriterion": ("StopAtMark", "CountToMark", "OfferedProfiles"),
    "CyclicPanel": ("FiveSignals",),
    "Forwarding": ("UsableAfter", "AlreadyRead", "EvidenceLeft"),
    "ReplayPanel": ("CyclicPanel",),
    "Transmitted": ("EvidenceLeft", "OrderedReceipt"),
    "PanelState": ("CyclicPanel", "EffectiveRepair"),
    "Retrospect": ("Transmitted",),
    "ThreeOutputs": ("Forwarding", "Retrospect", "EffectiveRepair"),
    "WireCount": ("EffectiveRepair",),
    "FiniteEmitter": ("PanelState", "LiveMessages"),
    "IntrinsicStream": ("FromChanges", "WireCount", "VisibleChange", "ThreeOutputs"),
    "PanelDecision": ("PanelState", "ServiceWindow"),
    "PublicRelease": ("ReleaseCriterion", "AfterEither", "ThreeOutputs", "PanelState"),
    "TwoReceipts": ("PublicRelease", "PanelDecision"),
    "OnlineControl": ("PanelDecision", "StorageBound", "ReplayPanel"),
    "PhysicalInputs": ("FirstDecision", "OnlineControl"),
    "ThreeModes": ("LiveSources", "OnlineControl", "PublicRelease"),
    "ForcedBounds": ("ForcedResponse", "LiveStream", "OnlineControl"),
    "FromCorrection": ("JoinedSwitch", "ForcedBounds", "IntrinsicStream", "PublicRelease"),
    "ServedWindow": ("ForcedMenus", "UnspentWindow", "ReopenAccess", "ThreeModes", "StorageBound"),
    "SharedRemedy": ("ServedWindow", "FirstResponse"),
    "LossFork": ("SharedRemedy",),
    "TwoSided": ("LossFork",),
    "LiveLoss": ("TwoSided", "RoutedStep"),
    "Redirection": ("RoutedStep", "ServedWindow", "LiveLoss"),
    "RunningTransfer": ("Redirection", "FromCorrection"),
    "AfterIntervention": ("OneRecovery", "RoutedStep", "ChoiceByReceipts"),
    "AfterRedirection": ("Redirection",),
    "IndependentReceipt": ("RoutedStep",),
    "InformationBoundary": ("RoutedStep", "Paths"),
    "PledgeSpace": ("Identity",),
    "RepairPaths": ("Redirection",),
    "ResponseTests": (),
    "InterventionCriterion": ("AfterIntervention", "MenuCriterion"),
    "PledgeMoves": ("PledgeSpace", "RequestWindow"),
    "SharedInputs": ("RepairPaths", "CausalMessages"),
    "AccessBoundary": ("InformationBoundary", "SharedInputs"),
    "InterventionTest": ("InterventionCriterion",),
    "PledgeGoals": ("PledgeMoves", "Paths", "RoutedStep"),
    "RequestWork": ("SharedInputs", "InformationBoundary"),
    "LocalObstruction": ("InterventionTest", "OfferedProfiles"),
    "PledgeAlways": ("PledgeGoals", "FinitePolicy"),
    "PledgeAwake": ("PledgeGoals", "InterventionCriterion"),
    "PledgeCounter": ("PledgeGoals", "MenuCriterion"),
    "PledgeDue": ("PledgeGoals",),
    "PledgeLower": ("PledgeGoals", "ReachableAnswers"),
    "RequestForcing": ("RequestWork",),
    "RequestGuide": ("RequestWork",),
    "RequestRelay": ("RequestWork",),
    "RequestSchedule": ("RequestWork",),
    "PledgeCriterion": ("PledgeLower", "PledgeCounter", "PledgeDue", "PledgeAlways"),
    "PledgeRecords": ("PledgeAwake",),
    "PledgeReplay": ("PledgeLower",),
    "RequestConflict": ("RequestForcing",),
    "RequestFilter": ("RequestForcing",),
    "RequestFrontier": ("RequestSchedule", "RequestRelay"),
    "RequestProgram": ("RequestSchedule",),
    "RequestTrace": ("RequestGuide", "AccessBoundary"),
    "SharedMemory": ("LiveLoss", "ResponseTests"),
    "PledgeEntry": ("PledgeCriterion", "Linearization", "CausalHeight", "FiniteReceipts"),
    "PledgeFirst": ("PledgeRecords",),
    "PledgeFree": ("PledgeRecords",),
    "RequestReach": ("RequestFilter", "RequestTrace", "RequestSchedule"),
    "RequestReadout": ("RequestProgram", "RequestFrontier", "IndependentReceipt"),
    "RequestSignal": ("RequestSchedule", "RequestTrace", "RequestRelay", "RequestForcing"),
    "RequestCriterion": ("RequestProgram", "RequestSignal", "RequestReach"),
    "RequestPlacement": ("RequestSignal", "RequestConflict", "RequestProgram"),
    "RequestLast": ("RequestCriterion", "RequestFrontier"),
    "RequestOutcomes": ("RequestCriterion",),
    "RequestEvidence": ("RequestLast", "IndependentReceipt"),
}
CORRECTION = tuple(CORRECTION_IMPORTS)


def check_dir_exact(directory: Path, expected: tuple[str, ...]) -> list[tuple[str, Path]]:
    if not directory.is_dir():
        raise FileNotFoundError(f"Missing directory: {directory}")
    found = {p.stem for p in directory.glob("*.lean") if p.is_file()}
    wanted = set(expected)
    if found != wanted:
        missing = sorted(wanted - found)
        extra = sorted(found - wanted)
        raise ValueError(f"{directory}: missing={missing}, extra={extra}")
    return [(name, directory / f"{name}.lean") for name in expected]


def plan_build(base_dir: Path = HERE, revisable_dir: Path = REVISABLE_DIR,
               labeled_dir: Path = LABELED_DIR, labels: bool = False,
               history_dir: Path = HISTORY_DIR, review_dir: Path = REVIEW_DIR,
               history: bool = False, formation_dir: Path = FORMATION_DIR,
               formation: bool = False, correction_dir: Path = CORRECTION_DIR,
               correction: bool = False):
    core = list(CORE_BASE)
    plan = check_dir_exact(base_dir, BASE)
    layers = [(BASE, ("Init", *CORE_BASE, *BASE))]

    if labels:
        label_core = (*CORE_BASE, *CORE_LABELS)
        core.extend(CORE_LABELS)
        for name in PROCESS:
            path = revisable_dir / f"{name}.lean"
            if not path.is_file():
                raise FileNotFoundError(f"Missing general process module: {path}")
            plan.append((name, path))
        plan.extend(check_dir_exact(labeled_dir, LABELED))
        layers.append((PROCESS, ("Init", *label_core, *PROCESS)))
        layers.append((LABELED, ("Init", *label_core, *BASE, *PROCESS, *LABELED)))

    if history or formation:
        core.extend(CORE_HISTORY)
        history_plan = check_dir_exact(history_dir, HISTORY)
        general_plan = history_plan[:len(HISTORY_GENERAL)]
        bridge_plan = history_plan[len(HISTORY_GENERAL):]
        plan.extend(general_plan)
        for name in BRANCHING_WINDOW:
            path = review_dir / f"{name}.lean"
            if not path.is_file():
                raise FileNotFoundError(f"Missing branching window module: {path}")
            plan.append((name, path))
        plan.extend(bridge_plan)
        layers.extend((
            (HISTORY_INQUIRY, ("Init", *HISTORY_INQUIRY)),
            (HISTORY_ORDER, ("Init", *BASE_WITHOUT_HISTORY_TREE, *HISTORY_INQUIRY, *HISTORY_ORDER)),
            (HISTORY_BOUNDARY, ("Init", *BASE, *HISTORY_INQUIRY, *HISTORY_ORDER, *HISTORY_BOUNDARY)),
            (BRANCHING_WINDOW, ("Init", CORE_UNIT)),
            (HISTORY_BRIDGES, ("Init", *HISTORY_INQUIRY, CORE_CONTINUATION, *BRANCHING_WINDOW)),
        ))

    if formation:
        plan.extend(check_dir_exact(formation_dir, FORMATION))
        layers.extend((
            (FORMATION_BASE, ("Init",)),
            (FORMATION_CONTEXT, ("Init", *FORMATION_BASE, *FORMATION_CONTEXT)),
            (FORMATION_NETWORK, ("Init", *FORMATION_BASE, *FORMATION_NETWORK)),
            (("SharedSubstitution",), ("Init", "Transfer", "Reuse")),
            (("DiagonalGraph",), ("Init", "SharedSubstitution", "Diagonal")),
            (("Unbounded",), ("Init", "SharedSubstitution", "PortBoundary")),
            *(
                ((mod,), ("Init", *deps))
                for mod, deps in FORMATION_LOCAL_IMPORTS.items()
            ),
            (("Resumption",), ("Init", "Material", "Matching", "FiniteTests", "Derivation")),
            (("FormationOrder",), ("Init", "Resumption", "LocalOrder")),
            (("SharedHistory",), ("Init", "Resumption", "FiniteUse")),
            (("HistoryUse",), ("Init", "Resumption", "UseSets", "RootedFit")),
            (("Retention",), ("Init", "HistoryUse", "UniformTests")),
            (("Incremental",), ("Init", "Retention", "After", "HeightBound", "SupplyUpdate")),
            (("CutOrder",), ("Init", "Extension", "Frontier")),
            (("NextEvent",), ("Init", "CutOrder", "CutDemand")),
            (("CutExchange",), ("Init", "CutOrder", "SquareEvents")),
            (("Openings",), ("Init", "NextEvent", "LastInputs")),
            (("OpeningPaths",), ("Init", "Openings", "FiniteRange")),
            (("OpeningLimit",), ("Init", "OpeningPaths", "InfiniteIndex", "PortBoundary")),
            (("JointSquare",), ("Init", "NextEvent", "CutSelection", "SquareEvents")),
            (("CutEvents",), ("Init", "OpeningPaths", "Reachable", "SquareEvents")),
            (("OpeningUse",), ("Init", "Openings", "RedirectEffect")),
            (("FiniteWiring",), ("Init", "EnabledWiring", "NextEvent")),
            (("ValueClosure",), ("Init", "FiniteWiring", "FiniteChoice", "FiniteRange")),
            (("ClosureBoundary",), ("Init", "ValueClosure", "ChangeBoundary")),
            (("FiniteOpening",), ("Init", "OpeningUse", "ValueClosure")),
            (("InputCuts",), ("Init", "OpeningUse")),
            (("PriorChange",), ("Init", "OpeningUse", "GeneratedChange")),
            (("RewiredCuts",), ("Init", "PriorChange", "InputCuts")),
            (("FinitePrior",), ("Init", "PriorChange", "FiniteOpening", "CutEvents")),
            (("PortConflict",), ("Init", "PriorChange", "FiniteRange", "PortBoundary")),
            (("JointFailure",), ("Init", "ValueClosure", "PortConflict")),
            (("FiniteExtension",), ("Init", "FinitePrior")),
            (("FiniteObstruction",), ("Init", "FiniteExtension", "JointFailure", "TreeDiagram")),
            (("ChainLifting",), ("Init", "OnePort", "Catalogue", "Openings")),
            (("OneSource",), ("Init", "ChainLifting", "RewiredCuts", "FiniteObstruction")),
            (("OneSourceBoundary",), ("Init", "OneSource", "FinitePrior")),
            (("InfinitePast",), ("Init", "PriorChange", "ClosureBoundary")),
            (("UnboundedPorts",), ("Init", "FinitePrior", "ClosureBoundary")),
            (("FiniteWitness",), ("Init", "OneSourceBoundary", "InfinitePast", "UnboundedPorts", "FiniteUse")),
            (("FiniteCones",), ("Init", "FinitePrior", "TreeDiagram")),
            (("Essential",), ("Init", "RewiredCuts", "FinitePrior")),
            (("EarlierChoice",), ("Init", "Essential")),
            (("Barrier",), ("Init", "Essential")),
            (("EssentialValues",), ("Init", "Essential")),
            (("BarrierValues",), ("Init", "Barrier", "EssentialValues", "LastInputs")),
            (("EssentialLimit",), ("Init", "EssentialValues", "PortBoundary", "GeneratedChange")),
            (("EssentialInputs",), ("Init", "Essential", "JointSupply")),
            (("JointNovelty",), ("Init", "EssentialInputs", "EarlierChoice", "PortBoundary")),
            (("EssentialBarrier",), ("Init", "Barrier")),
            (("InputWidth",), ("Init", "EssentialBarrier")),
            (("ActivityBeyond",), ("Init", "InputWidth")),
            (("FiniteImage",), ("Init", "InputWidth")),
            (("WidthWitness",), ("Init", "FiniteImage", "PortBoundary", "JointSimulation")),
            (("WidthBoundary",), ("Init", "WidthWitness", "ActivityBeyond")),
            (("SeedBoundary",), ("Init", "WidthBoundary", "OneSourceBoundary")),
            (("FreeValues",), ("Init", "EssentialBarrier", "JointSimulation")),
            (("EffectiveWidth",), ("Init", "FreeValues", "InputWidth", "JointSupply")),
            (("FiniteHull",), ("Init", "LastInputs")),
            (("FirstGain",), ("Init", "FiniteHull")),
            (("GainEnds",), ("Init", "FirstGain", "Openings")),
            (("AvailableInputs",), ("Init", "EnabledWiring", "FinitePart")),
            (("GainInputs",), ("Init", "GainEnds", "AvailableInputs")),
            (("GainOpening",), ("Init", "GainInputs", "ActivityBeyond")),
            (("IndependentSupply",), ("Init", "AvailableInputs")),
            (("FixedActivity",), ("Init", "GainOpening", "IndependentSupply")),
            (("ActivityOnset",), ("Init", "GainOpening", "IndependentSupply")),
            (("NestedGains",), ("Init", "GainInputs")),
            (("NewActivities",), ("Init", "GainInputs")),
            (("LimitActivation",), ("Init", "FixedActivity", "ActivityOnset", "InfiniteIndex", "PortBoundary")),
            (("SharedValues",), ("Init", "InputWidth")),
            (("WidthPool",), ("Init", "SharedValues", "ActivityOnset")),
            (("NeedsWidth",), ("Init", "WidthPool", "EssentialLimit")),
            (("DelayedInput",), ("Init", "AvailableInputs", "ActivityBeyond", "PortBoundary")),
            (("LastStepBoundary",), ("Init", "NeedsWidth", "DelayedInput")),
            (("PastFacts",), ("Init", "GainInputs")),
            (("ActualGains",), ("Init", "NewActivities", "PastFacts")),
            (("SourceChoices",), ("Init", "PastFacts", "JointSupply", "RunSelection")),
            (("PastTransfer",), ("Init", "SourceChoices")),
            (("ThroughGain",), ("Init", "PastTransfer", "NewActivities")),
            (("JointPast",), ("Init", "PastTransfer")),
            (("SourcePattern",), ("Init", "JointSimulation")),
            (("SourceBoundary",), ("Init", "JointPast", "SourcePattern", "PortBoundary")),
        ))

    if correction:
        if not (history or formation):
            core.append(CORE_UNIT)
            for name in BRANCHING_WINDOW:
                path = review_dir / f"{name}.lean"
                if not path.is_file():
                    raise FileNotFoundError(f"Missing branching window module: {path}")
                plan.append((name, path))
            layers.append((BRANCHING_WINDOW, ("Init", CORE_UNIT)))

        if not formation:
            for name in CORRECTION_FORMATION_IMPORTS:
                path = formation_dir / f"{name}.lean"
                if not path.is_file():
                    raise FileNotFoundError(f"Missing formation prerequisite module: {path}")
                plan.append((name, path))
            layers.extend(
                ((name,), ("Init", *deps))
                for name, deps in CORRECTION_FORMATION_IMPORTS.items()
            )

        plan.extend(check_dir_exact(correction_dir, CORRECTION))
        layers.extend(
            ((name,), ("Init", *deps))
            for name, deps in CORRECTION_IMPORTS.items()
        )

    return core, plan, layers


def make_env(out: Path, formal_dir: Path = FORMAL_DIR, base_env: Mapping[str, str] | None = None):
    toolchain = (formal_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    if not toolchain:
        raise ValueError(f"Empty toolchain file: {formal_dir / 'lean-toolchain'}")
    src_env = os.environ if base_env is None else base_env
    lake_env = {k: v for k, v in src_env.items() if k != "LEAN_PATH"}
    lake_env["ELAN_TOOLCHAIN"] = toolchain
    lean_env = dict(
        lake_env,
        LEAN_PATH=os.pathsep.join((str(out), str(formal_dir / ".lake/build/lib/lean"))),
        LEAN_NUM_THREADS="1",
    )
    return lake_env, lean_env


def _lean_names(names) -> str:
    return "[" + ", ".join(f"`{name}" for name in names) + "]"


def make_driver(modules, layers) -> str:
    imports = "\n".join(["import ProofAudit", *(f"import {m}" for m in modules)])
    layer_items = ",\n    ".join(
        f"({_lean_names(mods)}, {_lean_names(allowed)})" for mods, allowed in layers
    )
    return (
        f"{imports}\n\n"
        "open Lean\n\n"
        "run_cmd do\n"
        "  let env ← getEnv\n"
        "  let layers : List (List Name × List Name) := [\n"
        f"    {layer_items}\n"
        "  ]\n"
        "  for (modules, allowed) in layers do\n"
        "    for m in modules do\n"
        '      let some idx := env.header.moduleNames.idxOf? m | throwError "Missing {m}"\n'
        "      for imp in env.header.moduleData[idx]!.imports do\n"
        "        unless allowed.contains imp.module do\n"
        '          throwError "Disallowed import {imp.module} in {m}"\n\n'
        f"run_cmd Audit.auditModules {_lean_names(modules)}\n"
    )


def build(out: Path, labels: bool = False, history: bool = False,
          formation: bool = False, correction: bool = False) -> None:
    if not PROOF_AUDIT.is_file():
        raise FileNotFoundError(f"Missing ProofAudit module: {PROOF_AUDIT}")
    core, plan, layers = plan_build(
        labels=labels, history=history, formation=formation, correction=correction
    )
    lake_env, lean_env = make_env(out)

    subprocess.run(["./lakew", "build", *core], cwd=FORMAL_DIR, env=lake_env, check=True)
    lean = ["lean", "-j1", "-DwarningAsError=true"]
    subprocess.run(
        [*lean, "-R", PROOF_AUDIT.parent, "-o", out / "ProofAudit.olean", PROOF_AUDIT],
        cwd=out, env=lean_env, check=True,
    )
    for name, src in plan:
        subprocess.run(
            [*lean, "-R", src.parent, "-o", out / f"{name}.olean", src],
            cwd=out, env=lean_env, check=True,
        )

    driver = out / "_audit_driver.lean"
    driver.write_text(make_driver([name for name, _ in plan], layers), encoding="utf-8")
    subprocess.run([*lean, driver], cwd=out, env=lean_env, check=True)


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description="Compile and audit causal-order Lean modules.")
    parser.add_argument("--labels", action="store_true",
                        help="Also build Dao.Core.Unfolding, ProcessOrder/ProcessLanguage, and labeled/*.lean.")
    parser.add_argument("--history", action="store_true",
                        help="Also build Dao.Core.Unit, Dao.Core.Continuation, BranchingWindow, and history/*.lean.")
    parser.add_argument("--formation", action="store_true",
                        help="Also build formation/*.lean (implies --history).")
    parser.add_argument("--correction", action="store_true",
                        help="Also build correction/*.lean (and its BranchingWindow/formation prerequisites).")
    args = parser.parse_args(argv)
    with TemporaryDirectory(prefix="causal-order-") as tmp:
        build(
            Path(tmp),
            labels=args.labels,
            history=args.history,
            formation=args.formation,
            correction=args.correction,
        )


if __name__ == "__main__":
    main()
