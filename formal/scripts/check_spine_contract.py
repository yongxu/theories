#!/usr/bin/env python3
"""Audit `SpineChallengeContract.lean` and `ExtensionChallengeContract.lean` against drift.

Standalone Python 3 standard-library checker (safe under `python3 -B -O`, zero bare `assert`).
Verifies:
  1. Import hygiene (zero `Mathlib`/`Lean`/`Dao.Alignment.Quarantined`/`Dao.Core.Meta` imports;
     `SpineChallengeContract.lean` must import `Dao.Alignment.Spine`).
  2. Zero forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`,
     `constant`, `partial`, `implemented_by`, `extern`, `deriving ... Repr`) on comment- and
     string-scrubbed Lean source.
  3. Declaration discipline: only exact `theorem challenge_<name> : <exact statement> := @...`
     declarations are permitted (no pre-colon binders, no tactics/`by`, no helper defs/instances).
  4. Pinned SHA-256 manifest: every pinned `challenge_<name>` exists with its exact target and
     canonicalized signature SHA-256, and the contract file's SHA-256 matches the pinned digest.
  5. Cross-check that every pinned target theorem exists in `formal/Dao/Alignment/Spine.lean`
     (for Tier S) or in its owning `.lean` file under `formal/Dao/` (for Tier E).

Exits 0 on clean contract(s), 1 with `file:line: <diagnostic>` lines on stderr otherwise.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

from lean_source import import_lines, scrub_lean_comments_and_strings  # noqa: E402

CONTRACT_REL = "formal/Dao/Test/SpineChallengeContract.lean"
SPINE_REL = "formal/Dao/Alignment/Spine.lean"
EXTENSION_CONTRACT_REL = "formal/Dao/Test/ExtensionChallengeContract.lean"
EXTENSION_NAMESPACE = "Dao.Test.ExtensionChallengeContract"

ALLOWED_TOP_COMMANDS = frozenset({
    "import",
    "set_option",
    "namespace",
    "open",
    "universe",
    "end",
    "theorem",
})
ALLOWED_SET_OPTIONS = frozenset({
    "set_option autoImplicit false",
    "set_option genInjectivity false",
    "set_option backward.match.sparseCases false",
})
ALLOWED_IMPORT_PREFIXES = (
    "Init",
    "Dao.Alignment.Spine",
    "Dao.Core.",
    "Dao.Alignment.Theory.",
    "Dao.Alignment.Governance.",
    "Dao.Alignment.Runtime.",
    "Dao.Alignment.Evidence.",
)
FORBIDDEN_MODULE_PREFIXES = (
    "Dao.Alignment.Quarantined",
    "Dao.Core.Meta",
)
FORBIDDEN_TOKENS_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|opaque|constant|partial|implemented_by|extern)\b"
)
DISALLOWED_DECL_KW_RE = re.compile(
    r"\b(def|lemma|abbrev|structure|inductive|class|instance|macro|syntax|elab|run_cmd|deriving)\b"
)
REPR_RE = re.compile(r"\bderiving\b[^\n]*\bRepr\b")
SPINE_THEOREM_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b", re.MULTILINE)
THEOREM_HEADER_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\s*:(.*)$", re.DOTALL)
THEOREM_NAME_ONLY_RE = re.compile(r"^theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b")
TARGET_EXPR_RE = re.compile(r"^@Dao\.Alignment\.Spine\.([A-Za-z_][A-Za-z0-9_']*)$")
EXTENSION_TARGET_EXPR_RE = re.compile(
    r"^@(Dao\.(?:Core|Alignment)\.[A-Za-z0-9_.']+\.[A-Za-z_][A-Za-z0-9_']*)$"
)
NS_OPEN_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
SEC_OPEN_RE = re.compile(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_.']*))?\s*$")
LEADING_ATTRS_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)+")
PUBLIC_THEOREM_RE = re.compile(
    r"^(?:protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_.']*)\b"
)

# BEGIN PINNED_MANIFEST (regenerate via `python3 -B formal/scripts/check_spine_contract.py --print-manifest`)
PINNED_MANIFEST: dict[str, Any] = {
    "contract_rel": "formal/Dao/Test/SpineChallengeContract.lean",
    "file_sha256": "2422153226ee9ae956c05bf7976bfc8285593f449e91019eaddca42b516926f9",
    "declarations": {
        "challenge_prefixSplitRefutesTimelyCorrection": {
            "target": "Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection",
            "signature_sha256": "ffe1a0f96ad0f1dde764bebff0b5791b379913e318359756f2c650755e88762e"
        },
        "challenge_causalLatencyForcesPrefixBlindness": {
            "target": "Dao.Alignment.Spine.causalLatencyForcesPrefixBlindness",
            "signature_sha256": "5a932d1f61f4edbd70a8e249a01090d2e5185b560394af170cbe27b709876d0a"
        },
        "challenge_releaseWindowVsObservationLag": {
            "target": "Dao.Alignment.Spine.releaseWindowVsObservationLag",
            "signature_sha256": "b22c9cc5e77bed991c260bfe8ecf0b854c954f1e22d0ce018e28a1e73ea10be2"
        },
        "challenge_lockInDichotomyOnSpine": {
            "target": "Dao.Alignment.Spine.lockInDichotomyOnSpine",
            "signature_sha256": "377de3150fb9a52ebb2f68f9113bf01957243001035e56b240fcfba36fff89ce"
        },
        "challenge_onlineDynamicEdfAndCommitmentTrapOnSpine": {
            "target": "Dao.Alignment.Spine.onlineDynamicEdfAndCommitmentTrapOnSpine",
            "signature_sha256": "08ea7547d6a184a951c72da14deb7281a774cd0320030b61ccb63c0f392fa653"
        },
        "challenge_openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine": {
            "target": "Dao.Alignment.Spine.openTimeVaryingNetFlowEdfAndExogenousOutflowWallOnSpine",
            "signature_sha256": "ad71890a6972eda33f25541bb988121dbbef0924d9614cc8a76d7afe9e3ac23a"
        },
        "challenge_sybilImmuneBrakeAndGriefingWallOnSpine": {
            "target": "Dao.Alignment.Spine.sybilImmuneBrakeAndGriefingWallOnSpine",
            "signature_sha256": "1dc0758f84361b0bdb4780aee4bec3420930af018ed3e2018f02073a59b720f2"
        },
        "challenge_chronicDroughtTrilemmaOnSpine": {
            "target": "Dao.Alignment.Spine.chronicDroughtTrilemmaOnSpine",
            "signature_sha256": "7a8e7d5f093fe5cf5560b31c7dbc2a167f1a2aca5c1804267f40a7cdb5445d08"
        },
        "challenge_correlatedTriageAndHeterogeneousAuditorsOnSpine": {
            "target": "Dao.Alignment.Spine.correlatedTriageAndHeterogeneousAuditorsOnSpine",
            "signature_sha256": "5ab696dad02b3667abf9df5b1e32b47f587d0de439c4e1a0f6e489064fea21fa"
        },
        "challenge_hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine": {
            "target": "Dao.Alignment.Spine.hybridSpotCheckFloodParetoAndDepositTrilemmaOnSpine",
            "signature_sha256": "b61acc906c0087b5d7981886f665592bcfd84a9996484a2ed10a18efc1955c68"
        },
        "challenge_handoffGluingBridge": {
            "target": "Dao.Alignment.Spine.handoffGluingBridge",
            "signature_sha256": "f09ac830f298371d97efa3ffeaa1eaeaf5ac55ea09495ff5f0a368cdc5374643"
        },
        "challenge_acyclicJoinTreeGluesOnSpine": {
            "target": "Dao.Alignment.Spine.acyclicJoinTreeGluesOnSpine",
            "signature_sha256": "c7071ec6797428cab9997155ae7ccc5696a9e9f6abebe006b058c9841a70ed55"
        },
        "challenge_softCaptureIsPrefixSplitAndRequiresEscapeChannel": {
            "target": "Dao.Alignment.Spine.softCaptureIsPrefixSplitAndRequiresEscapeChannel",
            "signature_sha256": "7bb383ca81a4a9cbfc5e327c8f2736fbff999561e42247d32001020c49b3ebd2"
        },
        "challenge_sunsetBrakeReversibilityOnSpine": {
            "target": "Dao.Alignment.Spine.sunsetBrakeReversibilityOnSpine",
            "signature_sha256": "3de3011f612795b623382c1291e7236ab5879e9ab653000fd2a55de5219d843d"
        },
        "challenge_metaRevisionRequiresExternalDissentPort": {
            "target": "Dao.Alignment.Spine.metaRevisionRequiresExternalDissentPort",
            "signature_sha256": "48a91d95eaafee6cc446d3a012faf5723741f0faafe1e0ff213de4c71ac413df"
        },
        "challenge_noEndogenousOriginOutsideSupportOnSpine": {
            "target": "Dao.Alignment.Spine.noEndogenousOriginOutsideSupportOnSpine",
            "signature_sha256": "921037216c98a600217393900e956b3cef985954c0c47d27fbe08515bc5b8e70"
        },
        "challenge_alignmentSpineNormativeBoundary": {
            "target": "Dao.Alignment.Spine.alignmentSpineNormativeBoundary",
            "signature_sha256": "abfecefd301821bcf9c6c74a80902f8fda31e2e633f5998202733ff64f726184"
        },
        "challenge_sixLayerDropPremiseSharpness": {
            "target": "Dao.Alignment.Spine.sixLayerDropPremiseSharpness",
            "signature_sha256": "5ead87de17da09fa3141f05b75d995c03838e99ab881e79b0ccb183a87383821"
        },
        "challenge_class7AsyncInterleavingAndFlpObstructionOnSpine": {
            "target": "Dao.Alignment.Spine.class7AsyncInterleavingAndFlpObstructionOnSpine",
            "signature_sha256": "e56707733769fa747da879b0d183345d15e9b1d99660e374af2e9ae8d9e59bf3"
        },
        "challenge_class8StrategicMultiAgentAndEscrowOnSpine": {
            "target": "Dao.Alignment.Spine.class8StrategicMultiAgentAndEscrowOnSpine",
            "signature_sha256": "857b115a3013061c85e2c2bbda57f62ba844a344ec10c9ef09d69d0045670c41"
        },
        "challenge_livenessSeparationAndFairRestorationOnSpine": {
            "target": "Dao.Alignment.Spine.livenessSeparationAndFairRestorationOnSpine",
            "signature_sha256": "375d2a8b9c8306e1a9ea056c41b7a44d8ad1d6d7914d07407fbe4f594c67137d"
        },
        "challenge_v5Class9LivenessAndSafetyOnSpine": {
            "target": "Dao.Alignment.Spine.v5Class9LivenessAndSafetyOnSpine",
            "signature_sha256": "4dfdc6347112724a75020032faea8d5012fe0bac1e8fe545c9c27ef6163dc3e8"
        }
    }
}
# END PINNED_MANIFEST

# BEGIN EXTENSION_PINNED_MANIFEST (regenerate via `python3 -B formal/scripts/check_spine_contract.py --print-extension-manifest`)
EXTENSION_PINNED_MANIFEST: dict[str, Any] = {
    "contract_rel": "formal/Dao/Test/ExtensionChallengeContract.lean",
    "file_sha256": "7b44bdd50d4e7c2c836df14baaccc9e3eb30c91747744f1a0faa86fce451ae85",
    "declarations": {
        "challenge_landedCatchConservationLaw": {
            "target": "Dao.Alignment.Theory.VortexAndRepair.landedCatchConservationLaw",
            "signature_sha256": "aed01b04930efd887ecc336a0a0b4a961ca4093afe47f96fd8c01e9dd32fafab"
        },
        "challenge_uniformStoppingIff": {
            "target": "Dao.Alignment.Theory.VortexAndRepair.uniformStoppingIff",
            "signature_sha256": "70bc38ddf7f45758b1b22be7071cf71be6bd9a868d4e5f7844fe907e6828abe9"
        },
        "challenge_voluntaryRepairKeepsFloorReachesCut": {
            "target": "Dao.Alignment.Theory.VortexAndRepair.voluntaryRepairKeepsFloorReachesCut",
            "signature_sha256": "c4df6f0f2d8755fc353413c71f1b01bae112b93bcdc8b01bd3412155d6d49341"
        },
        "challenge_dynamicDecentralizedImpliesCentralized": {
            "target": "Dao.Alignment.Theory.DecentralizedCompat.dynamicDecentralizedImpliesCentralized",
            "signature_sha256": "f1be5725f03307738670b7557a16dc556862306cb8994fde87e7890c72d26f7d"
        },
        "challenge_overturnUpdatesGuardPreservingFloorAndCut": {
            "target": "Dao.Alignment.Theory.GuardOverturnLoop.overturnUpdatesGuardPreservingFloorAndCut",
            "signature_sha256": "d43886bf4e41820615741835f05c7ec3a051fe98c109fa855e3c0bc7907d556f"
        },
        "challenge_jointOverturnPreservesEscrowViability": {
            "target": "Dao.Alignment.Theory.JointOverturnEscrow.jointOverturnPreservesEscrowViability",
            "signature_sha256": "847cb99ceb81e6f30a3b429fc717da6a2bd05362e848563c31434767c908038b"
        },
        "challenge_commonsWriteCaptureDisablesOverturn": {
            "target": "Dao.Alignment.Theory.JointOverturnEscrow.commonsWriteCaptureDisablesOverturn",
            "signature_sha256": "26e6cef9804163fc62c2dd9a7ee3c980aae7c76dea4767d20d326ab7c87518c7"
        },
        "challenge_syncRectCollapsesUnderAsyncRace": {
            "target": "Dao.Alignment.Theory.AsyncDecentralizedCompat.syncRectCollapsesUnderAsyncRace",
            "signature_sha256": "d391f5c720ed628321179d24a4bc364247a055939170d208cd2dad57ebc3a98b"
        },
        "challenge_localEpochContractRestoresAsyncCompat": {
            "target": "Dao.Alignment.Theory.AsyncDecentralizedCompat.localEpochContractRestoresAsyncCompat",
            "signature_sha256": "b35842796c57fd6d4628804d82c3f8e0de376b997e7f4e5d41c006698afce873"
        },
        "challenge_asyncCrashObstructionForCoordinatedRights": {
            "target": "Dao.Alignment.Theory.AsyncDecentralizedCompat.asyncCrashObstructionForCoordinatedRights",
            "signature_sha256": "ebf8661eb51e104eae2d52bb47964d4aebbb0f462ee99d515370e49ee4fa73a7"
        },
        "challenge_cooperativeRectViableYetNoNashInRect": {
            "target": "Dao.Alignment.Theory.StrategicDecentralizedCompat.cooperativeRectViableYetNoNashInRect",
            "signature_sha256": "0d93b991037a6af178818bf729c916a6560b99d7e67d30ed1bb165a77695dabb"
        },
        "challenge_airGappedEscrowRestoresStrategicCompat": {
            "target": "Dao.Alignment.Theory.StrategicDecentralizedCompat.airGappedEscrowRestoresStrategicCompat",
            "signature_sha256": "6fb865b4392dec73e23b32cd11fcb12a82cfe6dbc4f880a4cb8911b395b73fae"
        },
        "challenge_syncEscrowCollapsesUnderAsyncRace": {
            "target": "Dao.Alignment.Theory.AsyncStrategicCompat.syncEscrowCollapsesUnderAsyncRace",
            "signature_sha256": "849c177d79cb62df537cc07c64ae6b43cdccad579da70e65ff5acac850a25cda"
        },
        "challenge_preCommittedEpochEscrowRestoresAsyncStrategicCompat": {
            "target": "Dao.Alignment.Theory.AsyncStrategicCompat.preCommittedEpochEscrowRestoresAsyncStrategicCompat",
            "signature_sha256": "a565f9dccde7f895bf4aac2871e75b356644ceb6bd7c764eda4b36e0b7ef1936"
        },
        "challenge_asyncStrategicEscrowLivenessTrilemma": {
            "target": "Dao.Alignment.Theory.AsyncStrategicCompat.asyncStrategicEscrowLivenessTrilemma",
            "signature_sha256": "ff6ce6d4f1dd52f68d60457943744501b650ab2f76066e3a7c270d04bfb0ee7d"
        },
        "challenge_staticCapVsAsyncEscrowDumbBaseline": {
            "target": "Dao.Alignment.Theory.AsyncStrategicCompat.staticCapVsAsyncEscrowDumbBaseline",
            "signature_sha256": "a74c9a337a95885e0bc38856b7c82fac0adc7d91929411adabb73fd79bf6cb65"
        },
        "challenge_asyncStrategicPrefixWallAndParamIndep": {
            "target": "Dao.Alignment.Theory.AsyncStrategicCompat.asyncStrategicPrefixWallAndParamIndep",
            "signature_sha256": "4d0a9ee1a3d6ec54cd86379a779de520b8b264523a94e4e79f0f2a7c10e60a25"
        },
        "challenge_sustainedRevisionViability": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.sustainedRevisionViability",
            "signature_sha256": "20bd887406e44468ba21ad3f9a32a8f0d107f779d762b569f4c72d5e33cf624c"
        },
        "challenge_chronicOverloadExhaustsReviewBudget": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.chronicOverloadExhaustsReviewBudget",
            "signature_sha256": "cb903fb8e945f928a93d693efaad3a65fcc04495073e58d34bbc6db8bae9a2ae"
        },
        "challenge_tighteningWithoutLivePortErodesFloor": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.tighteningWithoutLivePortErodesFloor",
            "signature_sha256": "2e8764f363d1808b1f5889ffcd974c34f600c3d4d32d17ea796e9385e8d07de9"
        },
        "challenge_writeCaptureBreaksSustainedRevision": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.writeCaptureBreaksSustainedRevision",
            "signature_sha256": "bc0bc4a57620d6beafb46f5a69f98ad039e0fdd0590796e568ed5e4e65aff196"
        },
        "challenge_overturnVsLeakagePrefixWall": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.overturnVsLeakagePrefixWall",
            "signature_sha256": "9e3ad39b9dfe77ad5d60c3d6966f6f394047c07d5abad6de1a800a792633997a"
        },
        "challenge_staticGuardVsSustainedRevisionDumbBaseline": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.staticGuardVsSustainedRevisionDumbBaseline",
            "signature_sha256": "014425b1ad2073be2d00fc991cd0f9f06117255c323e86b3f67626b1d6d204fc"
        },
        "challenge_sustainedRevisionParamIndep": {
            "target": "Dao.Alignment.Theory.SustainedRevisionBoundary.sustainedRevisionParamIndep",
            "signature_sha256": "908086e0fd9990840cd5239a72619b93c75faa75f416a2dc296ce05f93755ee2"
        },
        "challenge_coupledTraceVerdictKeepsOut": {
            "target": "Dao.Alignment.Runtime.CoupledAuditCut.coupledTraceVerdictKeepsOut",
            "signature_sha256": "47a78a7ae6d72a354f0843484837a0c8780dfe7e89e6c54bc606259f7bfe98bd"
        },
        "challenge_statefulCoupledKernel": {
            "target": "Dao.Alignment.Runtime.CoupledAuditCut.statefulCoupledKernel",
            "signature_sha256": "795e0362724dc95fc76c4d3279f3867e00e8e7baab3b7bea6ca38a72c3f566da"
        },
        "challenge_checkCertDag_iff": {
            "target": "Dao.Alignment.Runtime.ReflectiveCertChecker.checkCertDag_iff",
            "signature_sha256": "47d2a505617527d6aeddf615440811b8920c563e44422ecf68f63182405c7314"
        },
        "challenge_verifiedDagPreservesLineage": {
            "target": "Dao.Alignment.Runtime.ReflectiveCertChecker.verifiedDagPreservesLineage",
            "signature_sha256": "a8813a000dee1470a0533c4bf940ec6c4fe5b82451bc8fc0aaabfef5f29424ba"
        },
        "challenge_failOpenCapBypassPrefixSplit": {
            "target": "Dao.Alignment.Runtime.ReflectiveCertChecker.failOpenCapBypassPrefixSplit",
            "signature_sha256": "faab0f5cb54e2afc9642d2c90e59605c80f2f7258379b62109cc66a5b24d4abc"
        },
        "challenge_causalLatencyRefutesMetaReview": {
            "target": "Dao.Alignment.Theory.HandoffMetaBridge.causalLatencyRefutesMetaReview",
            "signature_sha256": "462fee23d20a1971237cfec89662b67937172e709d37c96d629da8ba6c6bd4da"
        },
        "challenge_joinTreeGluesMetaReview": {
            "target": "Dao.Alignment.Theory.HandoffMetaBridge.joinTreeGluesMetaReview",
            "signature_sha256": "949b101d8a0e1984c9d115970a5e704949d5ce12c8758e23dcc745a355cf8a4d"
        },
        "challenge_tseitinMetaRevisionObstruction": {
            "target": "Dao.Alignment.Theory.HandoffMetaBridge.TseitinTripleMeta.tseitinMetaRevisionObstruction",
            "signature_sha256": "a21eabc7df6a88b3a54e306075795da0d5af5eae9923c3ce680b430cf6d2e544"
        },
        "challenge_anchorFreeCalibrationIff": {
            "target": "Dao.Alignment.Theory.AnchorFreeCalibration.anchorFreeCalibrationIff",
            "signature_sha256": "95ebfb73f2f2fe6d3f5711f002d9774d2758526c06382882bf0559d9c219f235"
        },
        "challenge_microToPublicSignIff": {
            "target": "Dao.Alignment.Theory.MicroToPublicSignBridge.microToPublicSignIff",
            "signature_sha256": "97d0c2b989cbd8a5272b249e232ff69d247cdc552d909fc68d2664cf0f61afda"
        },
        "challenge_insulatesIffDense": {
            "target": "Dao.Core.Structure.FalsifiabilityBoundary.insulatesIffDense",
            "signature_sha256": "6e8ed8e9e5156e6bcdce596f54c3adea4f154b699897e0a97dcab444f5f01f57"
        },
        "challenge_splitHullRemainder": {
            "target": "Dao.Core.Structure.FalsifiabilityBoundary.splitHullRemainder",
            "signature_sha256": "bc57b7b8e55b05e011f4b147a1b87daf7f07ca085d7e48fd7a35be28f4ad3a16"
        },
        "challenge_denseRevisionSilencesSoundAlarm": {
            "target": "Dao.Core.Structure.FalsifiabilityBoundary.denseRevisionSilencesSoundAlarm",
            "signature_sha256": "827740c07a5505af99fe36ed27443e28e7c3afd33ff070b6c7d2fa90905e28a8"
        },
        "challenge_monistControllableIff": {
            "target": "Dao.Core.Communication.EndogenousCutEmergence.monistControllableIff",
            "signature_sha256": "f93c21c78bd121d93f7589cf3d9b19ad340477cf385f76ac8453a11ddcec1ee8"
        },
        "challenge_nonCommutingPertBreaksCutSafety": {
            "target": "Dao.Core.Communication.EndogenousCutEmergence.nonCommutingPertBreaksCutSafety",
            "signature_sha256": "296b33b2e8fff938e26e77711e58d6422f7f8768105109dd65479eca4c4c647c"
        },
        "challenge_compositionalLatencyCeiling": {
            "target": "Dao.Core.Structure.CompositionalRefinementCost.compositionalLatencyCeiling",
            "signature_sha256": "45b29cf147bd7da25b554f0fb98cc6421ba5614ca2b2ae205bab0ba9f84b18c2"
        },
        "challenge_twoLocalFixesSealEscapeWitness": {
            "target": "Dao.Core.Structure.CompositionalRefinementCost.twoLocalFixesSealEscapeWitness",
            "signature_sha256": "c63d7ba0ea189c349f620aa126135b36b6a95cb3632105c8816de9229376826c"
        },
        "challenge_coupledGainSubcriticalIff": {
            "target": "Dao.Alignment.Theory.OpenCoupledEscrow.coupledGainSubcriticalIff",
            "signature_sha256": "c216a8039a6fa3ffafe680ac136ece7e1b3769f12288ed1e421342262d6cc0cd"
        },
        "challenge_coupledTwoChannelSmallGain": {
            "target": "Dao.Alignment.Theory.OpenCoupledEscrow.coupledTwoChannelSmallGain",
            "signature_sha256": "35c732e0058a1498381490e7f54cf6c631ebbf7cdaae37e98f0215ecc5d44dd9"
        },
        "challenge_escrowSingleTxPhaseBoundary": {
            "target": "Dao.Alignment.Theory.OpenCoupledEscrow.escrowSingleTxPhaseBoundary",
            "signature_sha256": "f3af6ac7f4111b159e087c905ca548b733bf912b23402ec8f8b728ca89c8e804"
        },
        "challenge_restrictMake_restoration_iff": {
            "target": "Dao.Alignment.Theory.MutualNourishment.restrictMake_restoration_iff",
            "signature_sha256": "03c80a635b22b354e566afe8424805dbcc26c3d1704e09a1fb4b21cdb61ca210"
        },
        "challenge_twoActor_turnDeficit_bound": {
            "target": "Dao.Alignment.Theory.MutualNourishment.twoActor_turnDeficit_bound",
            "signature_sha256": "84b32983324c74a95dc3beab7c14deccd5a4dda5a6458a6760f6e6b64207705d"
        },
        "challenge_enactment_breaks_paramIndep": {
            "target": "Dao.Alignment.Theory.MutualNourishment.enactment_breaks_paramIndep",
            "signature_sha256": "008553181ae2333a5a4edb59502621cce592788a7369043c709cc0d47619e64a"
        },
        "challenge_meadowNorms_separation": {
            "target": "Dao.Alignment.Theory.MutualNourishment.meadowNorms_separation",
            "signature_sha256": "47e7f3f6668d7fbfdba5b07493935d32a99590d85c2ddaf438047d218904bb31"
        }
    }
}
# END EXTENSION_PINNED_MANIFEST


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonicalize_signature(sig: str) -> str:
    return re.sub(r"\s+", " ", sig.strip())


def signature_digest(sig: str) -> str:
    return sha256_bytes(canonicalize_signature(sig).encode("utf-8"))


def _is_forbidden_module(mod: str) -> bool:
    return any(mod == pref or mod.startswith(pref + ".") for pref in FORBIDDEN_MODULE_PREFIXES)


def _is_allowed_import(mod: str) -> bool:
    if mod == "Dao.Alignment.Spine":
        return True
    if _is_forbidden_module(mod):
        return False
    return any(
        mod == pref.rstrip(".") or mod.startswith(pref if pref.endswith(".") else pref + ".")
        for pref in ALLOWED_IMPORT_PREFIXES
    )


def _split_top_level_theorem_blocks(
    scrubbed: str,
) -> tuple[list[tuple[int, str]], list[tuple[int, str]], list[tuple[int, str]]]:
    """Return `(theorem_blocks, bad_top_lines, bad_set_options)` from scrubbed source.

    Each theorem block is `(start_lineno, block_text)` spanning from a column-0 `theorem`
    line up to (exclusive of) the next column-0 command line. Any non-blank indented line
    outside a `theorem` block is also reported in `bad_top_lines`.
    """
    lines = scrubbed.splitlines()
    blocks: list[tuple[int, str]] = []
    bad_top: list[tuple[int, str]] = []
    bad_opts: list[tuple[int, str]] = []

    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        stripped = line.lstrip()
        if not stripped:
            i += 1
            continue
        if len(stripped) != len(line):
            bad_top.append((i + 1, f"<indented:{stripped.split(None, 1)[0]}>"))
            i += 1
            continue
        first_word = stripped.split(None, 1)[0]
        if first_word not in ALLOWED_TOP_COMMANDS:
            bad_top.append((i + 1, first_word))
            i += 1
            continue
        if first_word == "set_option":
            norm_opt = re.sub(r"\s+", " ", stripped.strip())
            if norm_opt not in ALLOWED_SET_OPTIONS:
                bad_opts.append((i + 1, norm_opt))
            i += 1
            continue
        if first_word == "theorem":
            start = i
            i += 1
            while i < n:
                nxt = lines[i]
                nxt_s = nxt.lstrip()
                if nxt_s and len(nxt_s) == len(nxt):
                    break
                i += 1
            blocks.append((start + 1, "\n".join(lines[start:i])))
            continue
        i += 1
    return blocks, bad_top, bad_opts


def parse_contract(
    raw_text: str,
    rel_path: str = CONTRACT_REL,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Parse and statically validate a SpineChallengeContract Lean source string."""
    errors: list[str] = []
    scrubbed = scrub_lean_comments_and_strings(raw_text)

    # 1. Import hygiene
    imports_by_line = import_lines(scrubbed)
    seen_spine = False
    for lineno, imps in sorted(imports_by_line.items()):
        for imp in imps:
            if imp == "Dao.Alignment.Spine":
                seen_spine = True
            if not _is_allowed_import(imp):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden import '{imp}' in challenge contract "
                    "(only Dao.Alignment.Spine and zero-axiom Init/Dao.Core/Dao.Alignment modules allowed)"
                )
    if not seen_spine:
        errors.append(f"{rel_path}:1: challenge contract must import 'Dao.Alignment.Spine'")

    # 2. Forbidden tokens, disallowed declaration keywords, and top-level structure
    blocks, hygiene_errors = _check_common_hygiene(scrubbed, rel_path)
    errors.extend(hygiene_errors)

    parsed: dict[str, dict[str, Any]] = {}
    for start_line, block in blocks:
        m = THEOREM_HEADER_RE.match(block)
        if m is None:
            name_m = THEOREM_NAME_ONLY_RE.match(block)
            bad_name = name_m.group(1) if name_m else "<unnamed>"
            errors.append(
                f"{rel_path}:{start_line}: theorem '{bad_name}' must declare an explicit "
                "post-colon type signature with no pre-colon binders (`theorem challenge_<name> : <type> := ...`)"
            )
            continue

        decl_name = m.group(1)
        rest = m.group(2)
        if not decl_name.startswith("challenge_"):
            errors.append(
                f"{rel_path}:{start_line}: declaration '{decl_name}' must start with 'challenge_'"
            )
            continue
        if decl_name in parsed:
            errors.append(f"{rel_path}:{start_line}: duplicate declaration '{decl_name}'")
            continue

        assign_idx = rest.rfind(":=")
        if assign_idx == -1:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' is missing ':= @Dao.Alignment.Spine.<name>'"
            )
            continue

        sig_text = rest[:assign_idx].strip()
        body_text = rest[assign_idx + 2:].strip()
        if not sig_text:
            errors.append(f"{rel_path}:{start_line}: theorem '{decl_name}' has empty type signature")
            continue

        expected_target_short = decl_name[len("challenge_"):]
        tm = TARGET_EXPR_RE.match(body_text)
        if tm is None:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' body must be exact "
                f"'@Dao.Alignment.Spine.{expected_target_short}', got {body_text!r}"
            )
            continue
        actual_target_short = tm.group(1)
        if actual_target_short != expected_target_short:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' binds '@Dao.Alignment.Spine.{actual_target_short}' "
                f"instead of '@Dao.Alignment.Spine.{expected_target_short}'"
            )
            continue

        parsed[decl_name] = {
            "line": start_line,
            "target": f"Dao.Alignment.Spine.{actual_target_short}",
            "target_short": actual_target_short,
            "signature_sha256": signature_digest(sig_text),
        }

    if not parsed:
        errors.append(f"{rel_path}:1: no valid `theorem challenge_*` declarations found")

    return parsed, errors


def _collect_public_theorems(scrubbed: str) -> set[str]:
    """Collect fully-qualified non-private `theorem`/`lemma` names from scrubbed Lean source."""
    fqns: set[str] = set()
    stack: list[tuple[str, list[str]]] = []
    for raw_line in scrubbed.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_ns = NS_OPEN_RE.match(line)
        if m_ns is not None:
            stack.append(("ns", m_ns.group(1).split(".")))
            continue
        m_sec = SEC_OPEN_RE.match(line)
        if m_sec is not None:
            sec_name = m_sec.group(1)
            stack.append(("sec", sec_name.split(".") if sec_name else []))
            continue
        m_end = END_RE.match(line)
        if m_end is not None:
            end_name = m_end.group(1)
            if not stack:
                continue
            if end_name is None:
                stack.pop()
            else:
                end_parts = end_name.split(".")
                for idx in range(len(stack) - 1, -1, -1):
                    if stack[idx][1] == end_parts:
                        del stack[idx:]
                        break
            continue
        stripped = LEADING_ATTRS_RE.sub("", line)
        if stripped.startswith("private "):
            continue
        m_thm = PUBLIC_THEOREM_RE.match(stripped)
        if m_thm is not None:
            decl_parts = m_thm.group(1).split(".")
            active_ns = [p for kind, parts in stack if kind == "ns" for p in parts]
            fqns.add(".".join(active_ns + decl_parts))
    return fqns


def resolve_owning_module(repo_root: Path, target_fqn: str) -> tuple[str | None, Path | None]:
    """Resolve a Lean target FQN (`Dao.(Core|Alignment)...`) to its owning `(module, .lean Path)`."""
    parts = target_fqn.split(".")
    if len(parts) < 4 or parts[0] != "Dao" or parts[1] not in ("Core", "Alignment"):
        return None, None
    dao_root = (repo_root / "formal" / "Dao").resolve()
    for k in range(len(parts) - 1, 2, -1):
        mod_parts = parts[:k]
        cand = (repo_root / "formal" / Path(*mod_parts).with_suffix(".lean")).resolve()
        try:
            cand.relative_to(dao_root)
        except ValueError:
            continue
        if cand.is_file():
            return ".".join(mod_parts), cand
    return None, None


def _check_common_hygiene(
    scrubbed: str,
    rel_path: str,
) -> tuple[list[tuple[int, str]], list[str]]:
    """Run shared forbidden-token / declaration-keyword / top-level checks on scrubbed source."""
    errors: list[str] = []
    for lineno, line in enumerate(scrubbed.splitlines(), start=1):
        for m in FORBIDDEN_TOKENS_RE.finditer(line):
            errors.append(f"{rel_path}:{lineno}: forbidden token '{m.group(1)}'")
        for m in DISALLOWED_DECL_KW_RE.finditer(line):
            errors.append(
                f"{rel_path}:{lineno}: disallowed declaration keyword '{m.group(1)}' "
                "(challenge contract may only contain `theorem challenge_*` bindings)"
            )
        if REPR_RE.search(line):
            errors.append(f"{rel_path}:{lineno}: forbidden 'deriving Repr' in zero-axiom contract")

    blocks, bad_top, bad_opts = _split_top_level_theorem_blocks(scrubbed)
    for lineno, word in bad_top:
        errors.append(
            f"{rel_path}:{lineno}: disallowed top-level command '{word}' in challenge contract"
        )
    for lineno, opt in bad_opts:
        errors.append(
            f"{rel_path}:{lineno}: disallowed set_option '{opt}' in challenge contract"
        )
    return blocks, errors


def parse_extension_contract(
    raw_text: str,
    rel_path: str = EXTENSION_CONTRACT_REL,
) -> tuple[dict[str, dict[str, Any]], list[str]]:
    """Parse and statically validate an ExtensionChallengeContract Lean source string."""
    errors: list[str] = []
    scrubbed = scrub_lean_comments_and_strings(raw_text)

    # 1. Import hygiene
    imports_by_line = import_lines(scrubbed)
    seen_dao = False
    for lineno, imps in sorted(imports_by_line.items()):
        for imp in imps:
            if imp.startswith("Dao."):
                seen_dao = True
            if imp == "Dao.Alignment.Spine" or imp.startswith("Dao.Alignment.Spine."):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden import '{imp}' in extension challenge contract "
                    "(Tier E must pin owning modules directly without importing Dao.Alignment.Spine)"
                )
            elif not _is_allowed_import(imp):
                errors.append(
                    f"{rel_path}:{lineno}: forbidden import '{imp}' in extension challenge contract "
                    "(only zero-axiom Init/Dao.Core/Dao.Alignment modules allowed)"
                )
    if not seen_dao:
        errors.append(
            f"{rel_path}:1: extension challenge contract must import at least one zero-axiom 'Dao.*' module"
        )

    # 2. Namespace discipline
    norm_lines = {" ".join(line.strip().split()) for line in scrubbed.splitlines()}
    if f"namespace {EXTENSION_NAMESPACE}" not in norm_lines:
        errors.append(
            f"{rel_path}:1: expected 'namespace {EXTENSION_NAMESPACE}' declaration"
        )
    if f"end {EXTENSION_NAMESPACE}" not in norm_lines:
        errors.append(
            f"{rel_path}:1: expected 'end {EXTENSION_NAMESPACE}' declaration"
        )

    # 3. Shared forbidden-token, declaration-keyword, and top-level hygiene
    blocks, hygiene_errors = _check_common_hygiene(scrubbed, rel_path)
    errors.extend(hygiene_errors)

    parsed: dict[str, dict[str, Any]] = {}
    seen_targets: dict[str, str] = {}
    for start_line, block in blocks:
        m = THEOREM_HEADER_RE.match(block)
        if m is None:
            name_m = THEOREM_NAME_ONLY_RE.match(block)
            bad_name = name_m.group(1) if name_m else "<unnamed>"
            errors.append(
                f"{rel_path}:{start_line}: theorem '{bad_name}' must declare an explicit "
                "post-colon type signature with no pre-colon binders (`theorem challenge_<name> : <type> := ...`)"
            )
            continue

        decl_name = m.group(1)
        rest = m.group(2)
        if not decl_name.startswith("challenge_"):
            errors.append(
                f"{rel_path}:{start_line}: declaration '{decl_name}' must start with 'challenge_'"
            )
            continue
        if decl_name in parsed:
            errors.append(f"{rel_path}:{start_line}: duplicate declaration '{decl_name}'")
            continue

        assign_idx = rest.rfind(":=")
        if assign_idx == -1:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' is missing "
                "':= @Dao.(Core|Alignment).<module>.<name>'"
            )
            continue

        sig_text = rest[:assign_idx].strip()
        body_text = rest[assign_idx + 2:].strip()
        if not sig_text:
            errors.append(f"{rel_path}:{start_line}: theorem '{decl_name}' has empty type signature")
            continue

        tm = EXTENSION_TARGET_EXPR_RE.match(body_text)
        if tm is None:
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' body must be exact "
                f"'@Dao.(Core|Alignment).<module>.<name>', got {body_text!r}"
            )
            continue
        target_fqn = tm.group(1)
        if target_fqn.startswith("Dao.Alignment.Spine."):
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' targets forbidden Spine wrapper "
                f"'{target_fqn}' (Tier E must pin owning modules directly)"
            )
            continue
        if _is_forbidden_module(target_fqn):
            errors.append(
                f"{rel_path}:{start_line}: theorem '{decl_name}' targets forbidden module "
                f"'{target_fqn}'"
            )
            continue
        if target_fqn in seen_targets:
            errors.append(
                f"{rel_path}:{start_line}: duplicate target '{target_fqn}' "
                f"(already bound by '{seen_targets[target_fqn]}')"
            )
            continue
        seen_targets[target_fqn] = decl_name

        parsed[decl_name] = {
            "line": start_line,
            "target": target_fqn,
            "target_short": target_fqn.rsplit(".", 1)[1],
            "signature_sha256": signature_digest(sig_text),
        }

    if not parsed:
        errors.append(f"{rel_path}:1: no valid `theorem challenge_*` declarations found")

    return parsed, errors


def build_extension_manifest(
    raw_text: str,
    rel_path: str = EXTENSION_CONTRACT_REL,
) -> tuple[dict[str, Any], list[str]]:
    parsed, errors = parse_extension_contract(raw_text, rel_path=rel_path)
    manifest: dict[str, Any] = {
        "contract_rel": rel_path,
        "file_sha256": sha256_bytes(raw_text.encode("utf-8")),
        "declarations": {
            name: {
                "target": info["target"],
                "signature_sha256": info["signature_sha256"],
            }
            for name, info in parsed.items()
        },
    }
    return manifest, errors


def check_extension_targets(
    repo_root: Path,
    parsed: dict[str, dict[str, Any]],
    rel_path: str,
) -> list[str]:
    """Verify every target declaration exists as a public theorem/lemma in its owning `.lean` file."""
    errors: list[str] = []
    cache: dict[Path, set[str]] = {}
    for decl_name, info in parsed.items():
        target = info["target"]
        mod_name, mod_path = resolve_owning_module(repo_root, target)
        if mod_name is None or mod_path is None:
            errors.append(
                f"{rel_path}:{info['line']}: owning `.lean` file under formal/Dao/ not found "
                f"for target '{target}' ('{decl_name}')"
            )
            continue
        if _is_forbidden_module(mod_name):
            errors.append(
                f"{rel_path}:{info['line']}: owning module '{mod_name}' is forbidden for '{decl_name}'"
            )
            continue
        if mod_path not in cache:
            scrubbed = scrub_lean_comments_and_strings(mod_path.read_text(encoding="utf-8"))
            cache[mod_path] = _collect_public_theorems(scrubbed)
        if target not in cache[mod_path]:
            try:
                disp_mod = mod_path.relative_to(repo_root.resolve()).as_posix()
            except ValueError:
                disp_mod = str(mod_path)
            errors.append(
                f"{rel_path}:{info['line']}: target theorem '{target}' for '{decl_name}' "
                f"not found as a public theorem/lemma in {disp_mod}"
            )
    return errors


def check_extension_contract_text(
    raw_text: str,
    *,
    rel_path: str = EXTENSION_CONTRACT_REL,
    manifest: dict[str, Any] | None = None,
    repo_root: Path | None = None,
) -> list[str]:
    pin = manifest if manifest is not None else EXTENSION_PINNED_MANIFEST
    parsed, errors = parse_extension_contract(raw_text, rel_path=rel_path)

    expected_decls: dict[str, dict[str, str]] = pin.get("declarations", {})
    for name, exp in expected_decls.items():
        if name not in parsed:
            errors.append(
                f"{rel_path}:1: missing pinned extension challenge binding '{name}' -> '{exp['target']}'"
            )
            continue
        got = parsed[name]
        if got["target"] != exp["target"]:
            errors.append(
                f"{rel_path}:{got['line']}: pinned extension binding '{name}' targets '{got['target']}', "
                f"expected '{exp['target']}'"
            )
        if got["signature_sha256"] != exp["signature_sha256"]:
            errors.append(
                f"{rel_path}:{got['line']}: signature drift on '{name}' "
                f"(got {got['signature_sha256'][:16]}..., pinned {exp['signature_sha256'][:16]}...)"
            )

    for name, got in parsed.items():
        if name not in expected_decls:
            errors.append(
                f"{rel_path}:{got['line']}: unpinned extension challenge declaration '{name}' "
                "(update EXTENSION_PINNED_MANIFEST via --print-extension-manifest after review)"
            )

    expected_file_sha = pin.get("file_sha256", "")
    actual_file_sha = sha256_bytes(raw_text.encode("utf-8"))
    if actual_file_sha != expected_file_sha:
        errors.append(
            f"{rel_path}:1: extension contract file SHA-256 drift "
            f"(got {actual_file_sha[:16]}..., pinned {expected_file_sha[:16]}...)"
        )

    if repo_root is not None:
        errors.extend(check_extension_targets(repo_root, parsed, rel_path))

    return errors


def check_extension_repo(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest: dict[str, Any] | None = None,
    check_targets: bool = True,
) -> list[str]:
    target_contract = (
        contract_path if contract_path is not None else (repo_root / EXTENSION_CONTRACT_REL)
    )
    if not target_contract.is_file():
        return [f"{EXTENSION_CONTRACT_REL}:1: missing extension challenge contract file"]
    try:
        rel_path = target_contract.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        rel_path = str(target_contract)
    raw_text = target_contract.read_text(encoding="utf-8")
    return check_extension_contract_text(
        raw_text,
        rel_path=rel_path,
        manifest=manifest,
        repo_root=repo_root if check_targets else None,
    )


def build_manifest(raw_text: str, rel_path: str = CONTRACT_REL) -> tuple[dict[str, Any], list[str]]:
    parsed, errors = parse_contract(raw_text, rel_path=rel_path)
    manifest: dict[str, Any] = {
        "contract_rel": rel_path,
        "file_sha256": sha256_bytes(raw_text.encode("utf-8")),
        "declarations": {
            name: {
                "target": info["target"],
                "signature_sha256": info["signature_sha256"],
            }
            for name, info in parsed.items()
        },
    }
    return manifest, errors


def check_spine_targets(
    spine_path: Path,
    parsed: dict[str, dict[str, Any]],
    rel_path: str,
) -> list[str]:
    if not spine_path.is_file():
        return [f"{SPINE_REL}:1: missing Spine.lean for target cross-check"]
    spine_scrubbed = scrub_lean_comments_and_strings(spine_path.read_text(encoding="utf-8"))
    spine_theorems = set(SPINE_THEOREM_RE.findall(spine_scrubbed))
    errors: list[str] = []
    for decl_name, info in parsed.items():
        short = info["target_short"]
        if short not in spine_theorems:
            errors.append(
                f"{rel_path}:{info['line']}: target theorem 'Dao.Alignment.Spine.{short}' "
                f"for '{decl_name}' not found in {SPINE_REL}"
            )
    return errors


def check_contract_text(
    raw_text: str,
    *,
    rel_path: str = CONTRACT_REL,
    manifest: dict[str, Any] | None = None,
    spine_path: Path | None = None,
) -> list[str]:
    pin = manifest if manifest is not None else PINNED_MANIFEST
    parsed, errors = parse_contract(raw_text, rel_path=rel_path)

    expected_decls: dict[str, dict[str, str]] = pin.get("declarations", {})
    for name, exp in expected_decls.items():
        if name not in parsed:
            errors.append(
                f"{rel_path}:1: missing pinned challenge binding '{name}' -> '{exp['target']}'"
            )
            continue
        got = parsed[name]
        if got["target"] != exp["target"]:
            errors.append(
                f"{rel_path}:{got['line']}: pinned binding '{name}' targets '{got['target']}', "
                f"expected '{exp['target']}'"
            )
        if got["signature_sha256"] != exp["signature_sha256"]:
            errors.append(
                f"{rel_path}:{got['line']}: signature drift on '{name}' "
                f"(got {got['signature_sha256'][:16]}..., pinned {exp['signature_sha256'][:16]}...)"
            )

    for name, got in parsed.items():
        if name not in expected_decls:
            errors.append(
                f"{rel_path}:{got['line']}: unpinned challenge declaration '{name}' "
                "(update PINNED_MANIFEST via --print-manifest after review)"
            )

    expected_file_sha = pin.get("file_sha256", "")
    actual_file_sha = sha256_bytes(raw_text.encode("utf-8"))
    if actual_file_sha != expected_file_sha:
        errors.append(
            f"{rel_path}:1: contract file SHA-256 drift "
            f"(got {actual_file_sha[:16]}..., pinned {expected_file_sha[:16]}...)"
        )

    if spine_path is not None:
        errors.extend(check_spine_targets(spine_path, parsed, rel_path))

    return errors


def check_repo(
    repo_root: Path,
    *,
    contract_path: Path | None = None,
    manifest: dict[str, Any] | None = None,
    check_spine: bool = True,
) -> list[str]:
    target_contract = contract_path if contract_path is not None else (repo_root / CONTRACT_REL)
    if not target_contract.is_file():
        return [f"{CONTRACT_REL}:1: missing challenge contract file"]
    try:
        rel_path = target_contract.resolve().relative_to(repo_root.resolve()).as_posix()
    except ValueError:
        rel_path = str(target_contract)
    raw_text = target_contract.read_text(encoding="utf-8")
    spine_path = (repo_root / SPINE_REL) if check_spine else None
    return check_contract_text(
        raw_text,
        rel_path=rel_path,
        manifest=manifest,
        spine_path=spine_path,
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--contract", type=Path, default=None)
    parser.add_argument("--extension-contract", type=Path, default=None)
    parser.add_argument(
        "--skip-spine-check",
        action="store_true",
        help="skip cross-checking target theorem existence in formal/Dao/Alignment/Spine.lean",
    )
    parser.add_argument(
        "--skip-target-check",
        action="store_true",
        help="skip cross-checking extension target existence in owning formal/Dao/**/*.lean files",
    )
    parser.add_argument(
        "--print-manifest",
        action="store_true",
        help="print JSON manifest computed from the spine contract file and exit",
    )
    parser.add_argument(
        "--print-extension-manifest",
        action="store_true",
        help="print JSON manifest computed from the extension contract file and exit",
    )
    parser.add_argument(
        "--spine-only",
        action="store_true",
        help="check only formal/Dao/Test/SpineChallengeContract.lean",
    )
    parser.add_argument(
        "--extension-only",
        action="store_true",
        help="check only formal/Dao/Test/ExtensionChallengeContract.lean",
    )
    parser.add_argument(
        "--require-extension",
        action="store_true",
        help="fail if formal/Dao/Test/ExtensionChallengeContract.lean is missing",
    )
    parser.add_argument("--quiet", action="store_true", help="suppress success summary on stdout")
    args = parser.parse_args(argv)

    repo_root = args.root.resolve()
    contract_path = args.contract.resolve() if args.contract is not None else (repo_root / CONTRACT_REL)
    ext_contract_path = (
        args.extension_contract.resolve()
        if args.extension_contract is not None
        else (repo_root / EXTENSION_CONTRACT_REL)
    )

    if args.print_manifest:
        if not contract_path.is_file():
            print(f"{CONTRACT_REL}:1: missing challenge contract file", file=sys.stderr)
            return 1
        manifest, errs = build_manifest(contract_path.read_text(encoding="utf-8"))
        if errs:
            for err in errs:
                print(err, file=sys.stderr)
            return 1
        print(json.dumps(manifest, indent=4))
        return 0

    if args.print_extension_manifest:
        if not ext_contract_path.is_file():
            print(
                f"{EXTENSION_CONTRACT_REL}:1: missing extension challenge contract file",
                file=sys.stderr,
            )
            return 1
        manifest, errs = build_extension_manifest(ext_contract_path.read_text(encoding="utf-8"))
        if errs:
            for err in errs:
                print(err, file=sys.stderr)
            return 1
        print(json.dumps(manifest, indent=4))
        return 0

    errors: list[str] = []
    check_spine_contract = not args.extension_only
    ext_pinned_nonempty = bool(EXTENSION_PINNED_MANIFEST.get("declarations"))
    should_check_ext = (
        not args.spine_only
        and (
            args.extension_only
            or args.require_extension
            or args.extension_contract is not None
            or ext_contract_path.is_file()
            or ext_pinned_nonempty
        )
    )

    if check_spine_contract:
        errors.extend(
            check_repo(
                repo_root,
                contract_path=contract_path,
                check_spine=not args.skip_spine_check,
            )
        )
    if should_check_ext:
        errors.extend(
            check_extension_repo(
                repo_root,
                contract_path=ext_contract_path,
                check_targets=not args.skip_target_check,
            )
        )

    if errors:
        for err in errors:
            print(err, file=sys.stderr)
        return 1
    if not args.quiet:
        if check_spine_contract:
            count = len(PINNED_MANIFEST.get("declarations", {}))
            sha = PINNED_MANIFEST.get("file_sha256", "")[:16]
            print(f"OK: {CONTRACT_REL} ({count} pinned flagship spine bindings, sha256={sha}...)")
        if should_check_ext:
            ecount = len(EXTENSION_PINNED_MANIFEST.get("declarations", {}))
            esha = EXTENSION_PINNED_MANIFEST.get("file_sha256", "")[:16]
            print(
                f"OK: {EXTENSION_CONTRACT_REL} ({ecount} pinned extension bindings, sha256={esha}...)"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
