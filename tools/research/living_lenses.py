#!/usr/bin/env python3
"""Warp & Weft Living Lenses (`经纬活镜`) registry, import audit, and doc generator.

Pure Python stdlib, `-B -O`-safe (zero bare asserts, zero literal home paths).
Reads `periphery-manifest.json` and the actual `.lean` files on disk without mutating
sealed receipts or `Becoming.Kernel.*`, and maintains:
- `theories/becoming/results/data/living-lenses.json`
- `theories/becoming/LIVING-LENSES.md`
- `theories/becoming/LIVING-LENSES.zh.md`

Usage:
  python3 -B -O tools/research/living_lenses.py --write
  python3 -B -O tools/research/living_lenses.py --check
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import sys
from typing import Any

sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parents[2]
LEAN_ROOT = ROOT / "experiments/integrated-correction/general-framework/generative-basis/lean"
MANIFEST_PATH = LEAN_ROOT / "periphery-manifest.json"
OUT_JSON = ROOT / "theories/becoming/results/data/living-lenses.json"
OUT_EN = ROOT / "theories/becoming/LIVING-LENSES.md"
OUT_ZH = ROOT / "theories/becoming/LIVING-LENSES.zh.md"

# Current recorded baseline of primitive declarations across active periphery `.lean`
# files (non-`Becoming.*`). Ratcheted non-increasing by tests: `0` duplicates remain
# (`ParamIndep` and `FinitePrefix` are `0` in periphery, and
# `ScaleRenormalization.RenormalizationCore.FiberSplit` is the single canonical
# `FiberSplit` home exported across the `CrossScaleUnification` / `Tier1UnifiedSpine` /
# `CFP9AnalyticFrontiers` / `AestheticMirrorDeepening` hierarchy, as `Becoming.Kernel.Modal`
# defines `Closed`).
DUPLICATE_BASELINE = {
    "FiberSplit": 1,
    "ParamIndep": 0,
    "FinitePrefix": 0,
}

IMPORT_RE = re.compile(r"^\s*import\s+(?:all\s+)?([A-Za-z0-9_.]+)")
DUP_PATTERNS: dict[str, re.Pattern[str]] = {
    "FiberSplit": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:structure|def|abbrev|inductive)\s+FiberSplit\b",
        re.MULTILINE,
    ),
    "ParamIndep": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:def|abbrev|structure)\s+ParamIndep\b",
        re.MULTILINE,
    ),
    # Exclude domain-specific `FinitePrefixAgree` relations passed directly into
    # `Becoming.Kernel.Modal.agree_refutes_closed_cert` / `Becoming.FinitePrefixFirewall`.
    "FinitePrefix": re.compile(
        r"^\s*(?:public\s+|protected\s+)?(?:def|abbrev|structure)\s+FinitePrefix(?!Agree\b)\w*\b",
        re.MULTILINE,
    ),
}

PILLARS: list[dict[str, Any]] = [
    {
        "id": "P1",
        "code": "Observation-Closure",
        "zh": "观与盲",
        "en": "Observation & Closure",
        "turning_zh": "切象生盲：凡立有限之界，必截界外之因",
        "turning_en": "Boundary-Cutting Blindness: every finite summary collapses distinct worlds into one fiber",
        "zero_ax_core": [
            "Becoming.Kernel.Modal",
            "Becoming.FinitePrefixFirewall",
            "Becoming.EvaluativeIndependence",
            "Becoming.PremiseRecognition",
            "Becoming.PerformativeRecognition",
            "Becoming.Optimum",
        ],
        "op_and_constructive": [
            "OperationalSpace",
            "CrossScaleUnification",
            "AlignmentFrontiers",
            "ConstructiveSynthesis",
        ],
        "anchor_prefixes": [
            "Becoming.Kernel.Modal",
            "Becoming.FinitePrefixFirewall",
            "Becoming.EvaluativeIndependence",
            "Becoming.PremiseRecognition",
            "Becoming.PerformativeRecognition",
            "Becoming.Optimum",
            "Becoming.Quota",
            "Becoming.Blanket",
            "Becoming.Projection",
            "OperationalSpace",
            "AlignmentFrontiers",
            "ProjectionAudit",
            "CrossScaleUnification",
        ],
        "block_zh": "商映射失明 (`FiberSplit`)、聚合吞少数、自指回写污染、`验 ⊭`（时间前缀）与 `独 ⊭`（立场参数）双界",
        "block_en": "Quotient blindness (`FiberSplit`), aggregation blinding minorities, write-backedge taint, plus dual corollaries `验 ⊭` (time fiber) and `独 ⊭` (stance fiber)",
        "construct_zh": "信念窗精化 (`PartialObsSynthesis`)、写回空气隙 (`AirGapCut`)、不可预测私有高代价探针",
        "construct_en": "Belief refinement (`PartialObsSynthesis`), write provenance cut (`AirGapCut`), private unannounced costly probes",
    },
    {
        "id": "P2",
        "code": "Persistence-Dissipation",
        "zh": "存与耗",
        "en": "Persistence & Dissipation",
        "turning_zh": "立界维续与闭环竞时：生在`同`与`乱`之间，跟崩塌时钟赛跑",
        "turning_en": "Bounded Persistence & Clock Race: living viability threads between rigid lock (`同`) and overrun (`乱`)",
        "zero_ax_core": [
            "Becoming.Viability",
            "Becoming.Kernel.DissipativeOpen",
            "Becoming.DeadlineCore",
            "Becoming.PacedStock",
            "Becoming.ClosedCapture",
            "Becoming.SeamLoop",
        ],
        "op_and_constructive": [
            "OperationalSpace",
            "ProbabilityCore",
            "ObservationalChannels",
            "GenerativeViability",
            "ConstructiveSynthesis",
            "BipolarOpenTower",
        ],
        "anchor_prefixes": [
            "Becoming.Viability",
            "Becoming.Kernel.DissipativeOpen",
            "Becoming.DeadlineCore",
            "Becoming.PacedStock",
            "Becoming.ClosedCapture",
            "Becoming.SeamLoop",
            "Becoming.Dissipative",
            "Becoming.Stock",
            "Becoming.Amounts",
            "OperationalSpace",
            "GenerativeViability",
            "ProbabilityCore",
            "ObservationalChannels",
            "ConstructiveSynthesis",
            "BipolarOpenTower",
            "RealDynamics",
        ],
        "block_zh": "闭门抽干（凡定额耗散不得闭久）、余裕穿底创伤 (`乱`)、零余量僵死 (`同`)、滞后越过 `CutAt` 死线",
        "block_en": "Unfed closed drain, headroom breach / trauma (`乱`), zero-slack lock (`同`), lag missing `CutAt` deadline",
        "construct_zh": "最大守卫核 (`Modal.Gfp`)、四墙包络 (`FourWallEnvelope`)、DPI=零供给对耗散、随时审计 (`Ville`)、有界余量摆渡、`AG EF` 可撤回开放未来",
        "construct_en": "Viability kernel (`Modal.Gfp`), `FourWallEnvelope`, DPI as zero-supply pair dissipation, anytime `Ville`, bounded headroom ferry, `AG EF OpenFuture`",
    },
    {
        "id": "P3",
        "code": "Gluing-AntiScalarity",
        "zh": "合与阻",
        "en": "Gluing & Anti-Scalarity",
        "turning_zh": "跨界和生（和而不流）：交错语境否证单标量，局域皆安而合体可危",
        "turning_en": "Polyphonic Gluing (`和而不流`): crossed contexts refute single-scalar utility; locally safe parts can fail together",
        "zero_ax_core": [
            "Becoming.Kernel.Enriched",
            "Becoming.Kernel.FiniteCounting",
            "Becoming.LinearGluing",
            "Becoming.Boundaries",
            "Becoming.PolyComposition",
        ],
        "op_and_constructive": [
            "QuantumOperatorLayer",
            "CrossScaleUnification",
            "OverlappingBoundaries",
            "OverlapGapGluing",
            "HarmonyAesthetics",
            "OpenConcern",
        ],
        "anchor_prefixes": [
            "Becoming.Kernel.Enriched",
            "Becoming.Kernel.FiniteCounting",
            "Becoming.LinearGluing",
            "Becoming.LinearSystem",
            "Becoming.Boundaries",
            "Becoming.PolyComposition",
            "Becoming.DivisionAcrossConditions",
            "Becoming.StandpointReports",
            "Becoming.Contextual",
            "Becoming.ExteriorCAR",
            "QuantumOperatorLayer",
            "OverlappingBoundaries",
            "OverlapGapGluing",
            "HarmonyAesthetics",
            "OpenConcern",
            "ScopeOrderFormation",
        ],
        "block_zh": "交叉语境破单标量 (`total_refutes_crossed_relations`)、多环/奇偶/音差阻挫 (`2^p ≠ 3^q`)、并发抽干、OGP 步稳阻障",
        "block_en": "Scalar collapse refuted (`total_refutes_crossed_relations`), cycle/parity/comma frustration (`2^p ≠ 3^q`), concurrent drain, OGP local barrier",
        "construct_zh": "无守门人自生协作 (`APS`)、异质共语 (`CoLanguage`)、双向不介入互镜、复调协同 (`和而不流`)",
        "construct_en": "Arbiter-free self-generation (`APS`), heterogeneous `CoLanguage`, bilateral non-sovereign mirror, polyphonic coordination",
    },
    {
        "id": "P4",
        "code": "Diagonal-Unfolding",
        "zh": "展与开",
        "en": "Diagonal & Unfolding",
        "turning_zh": "生生无尽（灵 → 神）：任何完备图谱必留对角未言之缝，残差敞开方得升维",
        "turning_en": "Unbounded Unfolding (`生生不息`): every static total map leaves a diagonal unsaid; open residual ports drive emergence",
        "zero_ax_core": [
            "Becoming.Kernel.Diagonal",
            "Becoming.Kernel.PredicateIteration",
            "Becoming.OpenOntology",
        ],
        "op_and_constructive": [
            "OpenOntology",
            "OpenCarrierEmergence",
            "WorldModelLanguage",
            "PnPFrontierBridge",
            "UnificationFrontiers",
            "StructuralRecurrence",
        ],
        "anchor_prefixes": [
            "Becoming.Kernel.Diagonal",
            "Becoming.Kernel.PredicateIteration",
            "Becoming.CatalyticDiagonal",
            "Becoming.Diagonal",
            "OpenOntology",
            "OpenCarrierEmergence",
            "WorldModelLanguage",
            "PnPFrontierBridge",
            "UnificationFrontiers",
            "StructuralRecurrence",
            "OpenCarrierIdentity",
        ],
        "block_zh": "Lawvere/Löb 自指不完备 (`gap_unsaid`)、静态二值图谱陷阱、固定词表/维度的涌现失明、封闭自产幻境 (`metaSeal`)",
        "block_en": "Lawvere/Löb self-referential gap (`gap_unsaid`), static binary map dichotomy, fixed-vocab/dim emergence blindness, sealed hallucination",
        "construct_zh": "`OPEN_LOCUS` 三值敞开监督、世界残差触发新符号诞生 (`metaGuan`)、载体分裂/合并/升维 (`Unfolds`)",
        "construct_en": "`OPEN_LOCUS` tri-valued supervision, residual-triggered symbol birth (`metaGuan`), carrier split/merge/dimension lift (`Unfolds`)",
    },
]

SPINE_PERIPHERY_MODULES: dict[str, str] = {
    "OperationalSpace": "spine-operational",
    "ProbabilityCore": "spine-operational",
    "ObservationalChannels": "spine-operational",
    "QuantumOperatorLayer": "spine-operational",
    "ConstructiveSynthesis": "spine-constructive",
    "GenerativeViability": "spine-constructive",
}

ARCHIVED_CAPSTONES: set[str] = {
    "UniversalKernel",
    "RenewalBridge",
    "Becoming.FallibleInquiry",
    "BecomingReals",
}

TRANSVERSE_BRIDGE_MODULES: set[str] = {
    "DaoliL2",
    "DaoliGrammar",
    "DaoliUCIC",
    "StructuralBasis",
    "CompilerTarget",
    "BoundaryCalculus",
}

LENS_CLUSTERS: list[dict[str, Any]] = [
    {
        "id": "L-align",
        "en": "Alignment, Adversarial Oversight & Runtime Guards",
        "zh": "对齐、对抗监督与运行期护轨",
        "modules": [
            "AlignmentReals",
            "AlignmentFrontiers",
            "AlignmentLimits",
            "EvaluativeLegitimacy",
            "PolyTimeOversight",
            "ReflexiveEpistemicGame",
            "LightweightRuntimeTheory",
            "BatchCoordination",
            "CryptoClosure",
            "ProjectionAudit",
            "MovingFeatureCone",
            "FrontierB",
            "AttentionCommonsFraming",
        ],
        "razor": {
            "native_predicament_en": "When an AI learns the auditor's map or runs concurrently with other agents, how do we stop oversight from becoming an accomplice, a tyrant, or a blind score?",
            "native_predicament_zh": "当强智能读懂评估器并多主体并发运行在共享底座上时，监督如何既不做帮凶、也不代人执宰，还不被表面高分欺骗？",
            "irreducible_carrier_en": "Write-provenance DAGs & `AirGapCut`, eval-aware `δ`-leakage bounds, `QTree` / nonlinear evasion probes, `OPEN_LOCUS` tri-valued governance, and serialized multi-agent substrate gates.",
            "irreducible_carrier_zh": "写回因果图与 `AirGapCut`、评估感知泄漏上界、非线性规避探针、`OPEN_LOCUS` 三值监督与多主体共享底座序列化闸门。",
            "divergence_and_walls_en": "Real open-weight GPU trials (`EX3`/`EX5` in `TESTS.md`) broke linear subspace ablation via non-linear semantic deception, and 10-step lag / 96% probe aliasing broke `WE1-PNG` guards `30/30` times.",
            "divergence_and_walls_zh": "开源大模型真实 GPU 试验（`EX3`/`EX5`）以非线性语义欺骗击穿了线性子空间消融；10 步滞后与 96% 探针混叠各自以 `30/30` 击穿 `WE1-PNG` 护轨（`TESTS.md`）。",
        },
        "entry_links": [
            ("ALIGNMENT-FOUNDATION.md", "Alignment Foundation"),
            ("../../papers/alignment-limits-and-co-alignment/README.md", "Paper 22 (AL1/AL2)"),
            ("../../experiments/live-gpu-resident-guard/README.md", "GPU Resident Guard"),
        ],
    },
    {
        "id": "L-life-mind",
        "en": "Individuation, Living Recurrence & Genesis of Concern",
        "zh": "个体化、活系统与立心发生",
        "modules": [
            "BipolarOpenTower",
            "BipolarOpenTowerContinuous",
            "StructuralRecurrence",
            "StructuralRecurrenceDynamics",
            "ProtoValenceGenesis",
            "OpenCarrierEmergence",
            "OpenCarrierIdentity",
            "OpenOntology",
            "OpenFrontier",
            "ScopeOrderFormation",
            "Item12ScopePhaseBoundary",
            "OrderCondensation",
            "OpenConcern",
            "TransitionEscape",
            "EvolutionaryWay",
            "LivingCoexistence",
            "UnificationFrontiers",
            "MindGenesisChain",
            "EndogenousOrderEscape",
            "ScaleIrreducibility",
            "RemainingFormalClosures",
            "LivingMindMap",
        ],
        "razor": {
            "native_predicament_en": "How do discrete boundaries (`物`) turn into self-maintaining life (`生`), proto-valence, compressed concern, and genuine shift from merely seeing losses to counting them—without stealing normative authority?",
            "native_predicament_zh": "无生命之物如何先长出边界屏蔽与自维持，再长出趋避、压缩泛化、以及从“看见损失”到“真正计入排序”的跃迁，同时始终守住律不推义？",
            "irreducible_carrier_en": "Autopoietic boundary screening (`Bdy`/`Interior`), split/merge carrier lineages (`OpenCarrierIdentity`), replicator thresholds, compression-spillover scaling de-generalization walls, and `FourWallEnvelope`.",
            "irreducible_carrier_zh": "内生边界屏蔽（`物→生`）、载体分裂合并谱系、复制子分岔阈值、缩放逆泛化墙（`CS1`）与四墙包络（`BipolarOpenTower`）。",
            "divergence_and_walls_en": "Flour-beetle life-stage refutation (`UE31b`) defeated our coarse 3-number summary (`0.83` vs `0.004`), and `CS1` proved scale capacity can shrink generalized care back into parasitic lookup.",
            "divergence_and_walls_zh": "面粉甲虫反驳试验（`UE31b`）以 `0.83` 对比 `0.004` 推翻了过粗三指标摘要；`CS1` 揭示容量扩大后反而出现“精准算计抛弃无回馈者”的逆泛化墙。",
        },
        "entry_links": [
            ("chapters/08-METHOD.md", "Chapter 8 Method"),
            ("../../papers/mind-genesis-chain-and-persuasive-framing/README.md", "Paper 25 (MG1)"),
            ("../../papers/seeing-to-counting-and-awakening/README.md", "Paper 23 (OC1)"),
        ],
    },
    {
        "id": "L-language-cognition",
        "en": "Mind, Neural Dynamics, Language & World Models",
        "zh": "心智、神经、语言与世界模型",
        "modules": [
            "WorldModelLanguage",
            "LanguageEmergenceGrounding",
            "CorpusCoevolution",
            "LivingLanguageDynamics",
            "NeuralCognitiveDynamics",
            "NeuroBoundaryBridges",
            "CognitiveAttractors",
            "AffectiveAttractors",
            "EndogenousDiscovery",
            "ContinuousConceptEmergence",
            "FiniteSampleNonlinearDiscovery",
            "CharacterPolymorphism",
            "CompressionSpillover",
            "MultiLevelCodes",
            "SymbolicFlow",
            "HumanAICoLearning",
            "IntersubjectiveScopeWidening",
            "FreeEnergyReals",
            "ExpectedFreeEnergyReals",
            "CellsUnderNoise",
            "LinearBlankets",
            "LinearInternalModel",
            "RobustInternalModel",
            "LearnedInternalModel",
            "RobustInternalModelStability",
            "ProbabilisticLearning.Agnostic",
            "ProbabilisticLearning.UpdatesKeepFree",
            "ProbabilisticLearning.Hedge",
            "ProbabilisticLearning.PosteriorConcentration",
            "StatisticalLearningBounds",
            "QuantitativeTransfer",
            "SurvivalDistinguishability",
            "InterfaceBits",
            "PlaneFixedPoint",
            "RegimeReals",
            "Representation",
            "Representation.Perron",
            "Representation.PerronGap",
            "Representation.PerronPrimitive",
            "Representation.PerronIrreducible",
        ],
        "razor": {
            "native_predicament_en": "How do neural superpositions condense into symbols, train across corpus generations without semantic echo drift, route drives like shame vs guilt, and widen concern via shared language?",
            "native_predicament_zh": "神经网络叠加激活如何凝结为符号？多代语料自训何时滑向回音锁死？羞耻闭口与愧疚修补如何分岔？公共语言与互镜为何能扩心却也能沦为宣传与伪善？",
            "irreducible_carrier_en": "Superposition coherence dictionaries (`M > d` aliasing), dual-timescale plasticity tubes, `X → X元 ↔ 元X` corpus sediment feedback, affective valence gating, and 5-wall hypocritical word–deed probes.",
            "irreducible_carrier_zh": "叠加态相干字典（`M > d` 混叠墙）、快慢双时间尺度可塑性管、`X → X元 ↔ 元X` 语料沉淀回流、情绪端口门控与五墙言行分裂探针。",
            "divergence_and_walls_en": "`B4`/`B5` neural stress trials showed 25–50% guarded collapse and 4/11 failed predictions (`TESTS.md`), and `ISW1` Phase-Grid mapped exact hypocrisy invasion below critical probe effort `m*`.",
            "divergence_and_walls_zh": "`B4`/`B5` 神经压力试验出现 25–50% 护轨失效与 4/11 预测落空；`ISW1` 试界场精确测出探测代价低于阈值 `m*` 时“满口对称却行榨取”的伪善相变墙。",
        },
        "entry_links": [
            ("topics/ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md", "Endogenous Modeling & Language"),
            ("../../papers/intersubjective-scope-widening/README.md", "Paper 24 (ISW1)"),
            ("results/records/affective-attractors-and-moral-alignment.md", "Affective Attractors"),
        ],
    },
    {
        "id": "L-physics-geometry",
        "en": "Physics, Quantum Foundations & Cross-Scale Geometry",
        "zh": "物理、量子基础与跨尺度几何",
        "modules": [
            "EntropyProduction",
            "CausalFlowPhysics",
            "CausalSpaceProjection",
            "InevitableLaws",
            "MultiObserverNoGo",
            "QuantumUniqueness",
            "QuantumOnticFoundations",
            "QuantumDeepFoundations",
            "QuantumFrontierFoundations",
            "QuantumMultiBody",
            "CFP9DiscreteGaugeGravity",
            "CFP9AnalyticFrontiers",
            "UmegakiDPI",
            "InfiniteDimOperational",
            "ScaleRenormalization",
            "CrossScaleUnification",
            "AlgebraicCancellation",
            "RealDynamics",
            "SlowingDown",
            "FoldBifurcation",
            "Tier1UnifiedSpine",
            "CausalMetricEquivalence",
            "GravityAttractionBridge",
            "CausalContinuumPreGeometry",
            "LorentzianContinuumEmergence",
            "TypeIIIQNEC",
            "DiscreteLorentzianSplitting",
            "NonlinearNullConeGravity",
            "Wall2QuantumGravityNoGo",
            "LorentzianSplittingTheorem",
            "ApproxHSMIAndEffectiveQNEC",
            "ApproxHSMIAndFiniteCapacityQNEC",
        ],
        "razor": {
            "native_predicament_en": "What survives renormalization coarse-graining, continuous quantum ontic constraints, C*-algebraic non-broadcasting, and curved Wasserstein transport where flat TV distance cannot distinguish states?",
            "native_predicament_zh": "连续物理测度下的重整化粗粒化、连续 PBR 互奇异性、C* 代数不可广播性、以及 `CAT(0)` vs `S²` 正负曲率在等全变差下仍分离的 `W₁` 输运，各自有什么硬边界？",
            "irreducible_carrier_en": "Continuous `[MeasurableSpace]`, complex Hilbert/C*-algebras, `W₁` & `MeanWidth` convex geometry, discrete gauge holonomy / holographic QEC cuts, and DV-to-minimax `θ`-interpolation.",
            "irreducible_carrier_zh": "连续可测空间、复希尔伯特/C* 代数、Wasserstein-1 与平均宽度凸几何、离散规范和乐与全息 QEC 截割、Donsker–Varadhan `θ` 连续插值。",
            "divergence_and_walls_en": "Explicitly carries Mathlib analytic axioms (`propext`, `Classical.choice`, `Quot.sound`) outside L0 zero-axiom reach, and `ScaleRenormalization` / `CFP9` fail wherever RG flow loses Markov closure or gauge slicing hits Gribov horizons.",
            "divergence_and_walls_zh": "明确需要 Mathlib 连续分析公理体系（超出零公理素核边界），且在 RG 失去马尔可夫闭合或规范场遇 Gribov 视界处给出明确失灵边界。",
        },
        "entry_links": [
            ("results/records/cross-scale-unification-windows-and-conditioning.md", "Cross-Scale Unification"),
            ("results/records/quantum-deep-foundations-measure-pbr-highdim-microcausality.md", "Quantum Deep Foundations"),
            ("results/records/infinite-dimensional-operational-base-and-exergy-bridge.md", "Infinite-Dim OperationalSpace"),
        ],
    },
    {
        "id": "L-computation-complexity",
        "en": "Computation, Circuits & Combinatorial Barriers",
        "zh": "计算、电路与组合复杂度壁垒",
        "modules": [
            "PnPFrontierBridge",
            "QuantumShallowAdvantage",
            "QuantumAC0Advantage",
            "FaultTolerantShallowQuantum",
            "OverlapGapGluing",
            "KRWComposition",
            "CompositionalDepth",
            "ComplexityBarriers",
            "ComputationalArrow",
            "KolmogorovCodes",
            "KolmogorovPairing",
            "KolmogorovHalting",
            "InfoTheoryClosure",
            "ResourceSpectrum",
            "DualGluing",
            "ProbabilityClosure",
            "CatClosure",
            "MetamathematicalMinimalBasis",
        ],
        "razor": {
            "native_predicament_en": "Why do local step-bounded solvers fail across overlap gaps while global algebra leaps over them, why do shallow quantum circuits beat classical light cones, and how far do circuit-compression lower bounds actually reach?",
            "native_predicament_zh": "为什么受限局域求解器在重叠间隙（OGP）前卡死、全局消元却能一步跳越？浅层量子光锥为何胜过经典电路？Williams 与超线性线电路 `FastCAPP` 下界的真范围壁垒究竟划在哪里？",
            "irreducible_carrier_en": "3D RHG syndrome spacetime distance (`p_circ`), 2D GHZ parity light-cone isolation, Williams `FastCAPP → NEXP ⊄ C` non-black-box diagonalization, OGP local-stability gaps, and Kolmogorov incompressibility.",
            "irreducible_carrier_zh": "三维 RHG 时空码距与容错阈值、二维 GHZ 奇偶光锥隔离、Williams 非黑盒对角化、XORSAT 重叠间隙及柯尔莫哥洛夫不可压缩计数。",
            "divergence_and_walls_en": "Explicitly proves `ParamIndep` scope boundaries (`NEXP ⊭ NP`, `QNC⁰ ≠ NC⁰ ⊭ P ≠ BQP`): none of these circuit/query separations resolve ZFC-open `P vs NP`.",
            "divergence_and_walls_zh": "严格显式标明复杂度作用域界（`NEXP ⊭ NP`、`QNC⁰ ≠ NC⁰ ⊭ P ≠ BQP`）：没有任何条定理越界宣称证明了 `P ≠ NP`。",
        },
        "entry_links": [
            ("results/records/pnp-frontier-bridge-and-complexity-walls.md", "PnP Frontier Bridge"),
            ("results/records/quantum-shallow-circuit-advantage-and-light-cone-bound.md", "Quantum Shallow Advantage"),
            ("results/records/overlap-gap-gluing-and-step-stability.md", "Overlap-Gap Gluing"),
        ],
    },
    {
        "id": "L-harmony-society",
        "en": "Harmony, Aesthetics & Multi-Agent Co-Existence",
        "zh": "和乐、审美与多主体社会协同",
        "modules": [
            "HarmonyAesthetics",
            "AestheticCognitionMirror",
            "AestheticMirrorDeepening",
            "AestheticMirrorHA4",
            "SocietalAllostasis",
            "InstitutionalDynamics",
            "OverlappingBoundaries",
            "InterconnectedBecoming",
            "ImmanentChain",
            "SeeingTheWay",
            "EpistemicConcernUnification",
        ],
        "razor": {
            "native_predicament_en": "Why is uniform sameness (`同`) fragile while distinct-frequency harmony (`和`) sustains? How do negative space (`侘寂`), bounded dissonance, institutional exit/voice, and multi-party ceasefire (`止戈`) hold a common future open?",
            "native_predicament_zh": "为何“同则不继，和实生物”？音律五度音差、审美留白（`侘寂`）与受控不协和、组织“退出 vs 发声”反馈、以及多主体冲突止戈，如何共同撑起不抹杀差异的协同？",
            "irreducible_carrier_en": "Pythagorean comma minimax (`12-TET` vs wolf fifth), discrete Kuramoto phase entrainment (`Δ ≠ 0`), `NegativeSpaceFrame` slack, institutional rate-race loops, and rotating custodial seedbeds (`LivingCoexistence`).",
            "irreducible_carrier_zh": "音律逗号极小极大折衷、离散 Kuramoto 异频同步（`Δ ≠ 0`）、`NegativeSpaceFrame` 共创留白、退出/发声竞争率与多方冲突止戈结构。",
            "divergence_and_walls_en": "Zero-slack craft becomes brittle under tiny drift; stochastic shock variance pushes bounded excursions across the irreversible trauma wall; and in `HA4` high probe aliasing breaks multi-cycle frustration monitors.",
            "divergence_and_walls_zh": "零余量完美在微扰下即碎裂；随机冲击方差可把受控探索推过不可逆创伤线；`HA4` 证明高频探针混叠同样会击穿多环阻挫监视器。",
        },
        "entry_links": [
            ("results/records/harmony-aesthetics-and-six-word-boundaries.md", "Harmony & Six-Word Boundaries"),
            ("results/records/aesthetic-mirror-frustration-and-cognitive-learning.md", "Aesthetic Mirror"),
            ("../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries.lean", "Overlapping Boundaries"),
        ],
    },
]

TRANSVERSE_RAZOR: dict[str, Any] = {
    "id": "T-common-ground",
    "en": "Common Ground & Open Relational Language (`公 ⇄`)",
    "zh": "公共桥面与开放关系语言（`公 ⇄`）",
    "native_predicament_en": "How can mathematicians, engineers, artists, and classical Chinese / world wisdom traditions inspect the exact same structural claims without reducing living traditions to Lean axioms or drowning practice in prose?",
    "native_predicament_zh": "数学家、工程师、艺术家与跨文明经典如何在同一张可核验底图上真正互相听懂，既不把活传统粗暴还原成形式公理，也不让自然语言在无核验下滑向空谈？",
    "irreducible_carrier_en": "Erlangen cross-carrier structural basis, `DaoliNativeKernel` (`L1`), controlled Chinese/English semantic compiler (`daoli-wasm/`), 28-group `CROSSWALK`, and `DAOLI-ROSETTA` crest/ID mapping.",
    "irreducible_carrier_zh": "爱尔兰根跨载体结构基、`DaoliNativeKernel` 关系核、开放中文关系语义编译器（`daoli-wasm/`）、`28` 组跨文明 `CROSSWALK` 与可追溯铭文桥。",
    "divergence_and_walls_en": "Strict `独 ⊭` firewall (`COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN`) refuses compiling descriptive laws into normative mandates; Classical traditions diverge across dozens of recorded rows (`Diverges` / `Contrary` in `CROSSWALK.md`).",
    "divergence_and_walls_zh": "编译器严格执行 `独 ⊭`（`COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN`）拒绝从定律偷渡命令；跨文明对读公开留存大量 `相分` 与 `相反` 条目，绝不强行合流。",
}

OLD_TAXONOMY_FOLD: list[dict[str, str]] = [
    {
        "old_system": "7 Mother Structures (`KERNEL.md` pre-consolidation)",
        "fate_zh": "已在 `KERNEL{.zh}.md` 实装收束为纵轴 `经`：`#1/#2`（`Gfp`/耗散）归 `P2`；`#3/#4`（商盲/吸锁）归 `P1`；`#5` 跨 `P2/P3`；`#6` 跨 `P3/P4`；`#7 ConstructiveSynthesis` 归回正交“构策面 (`构 ⊤`)”",
        "fate_en": "Implemented directly inside `KERNEL{.zh}.md` as the Warp (`经`): `#1/#2` (`Gfp`/dissipation)->`P2`; `#3/#4` (quotient blindness/capture)->`P1`; `#5`->`P2/P3`; `#6`->`P3/P4`; `#7 ConstructiveSynthesis` re-seated orthogonally as Constructive Dual (`构 ⊤`)",
    },
    {
        "old_system": "`WISDOM-KERNEL` Slots `K1–K12`",
        "fate_zh": "保留机器 ID 零破坏；呈现上直接按 `P1` (`K1,K9`)、`P2` (`K2,K3,K6,K7,K10,K11`)、`P3` (`K4,K8,K12`)、`P4` (`K5,K12`) 归入四柱投影窗",
        "fate_en": "Keep stable IDs `K1–K12`; display directly as 12 translation windows under Pillars `P1` (`K1,K9`), `P2` (`K2,K3,K6,K7,K10,K11`), `P3` (`K4,K8,K12`), `P4` (`K5,K12`)",
    },
    {
        "old_system": "3 Thematic Continents (`TERMINOLOGY.md` §1)",
        "fate_zh": "由开放情境棱镜 (`纬轴`: `L-align` .. `L-harmony-society`) 优雅替代；旧链接 `ENDOGENOUS-MODELING-AND-LANGUAGE` 保留作 `L-language-cognition` 主读物",
        "fate_en": "Superseded by open Situational Lenses (`纬轴`); link targets such as `ENDOGENOUS-MODELING-AND-LANGUAGE` remain live inside `L-language-cognition`",
    },
    {
        "old_system": "2D Skeleton (`三域 · 二不推 · 公`)",
        "fate_zh": "保留为唯一**认识论护栏轴**（管核验分界与 `⊭` 禁令），不再与动力学四柱混为一谈",
        "fate_en": "Preserved intact as the orthogonal **Epistemic Guardrail** (evidence & `⊭` boundaries), cleanly separated from the 4 dynamical pillars",
    },
    {
        "old_system": "`4×2` Eight-Glyph Matrix & `ONE-PAGE` 4 Modes / `T1–T8`",
        "fate_zh": "四模式（延·盲·锁·转）精确对应 `P1–P3` 相变切片；八字（物↔子·动↔生·位↔命·灵↔神）作为 `P2/P4` 动力学纵轴的汉语直观展开",
        "fate_en": "Four modes map onto `P1–P3`; the 4×2 glyph chain (`物↔子·动↔生·位↔命·灵↔神`) serves as the vernacular dynamical unfolding of `P2`→`P4`",
    },
    {
        "old_system": "`ALIGNMENT-FOUNDATION` 9 Questions",
        "fate_zh": "完整保留在对齐专属棱镜 `L-align` 内作为 AI 安全问诊入口，不作为全仓通用本体分类",
        "fate_en": "Preserved as the diagnostic entry inside Lens `L-align` (`Alignment`), no longer acting as repo-wide ontology",
    },
    {
        "old_system": "20-Link Landing Table (`README`) & `CANONICAL-MAP` (already archived)",
        "fate_zh": "人类导航统一收束为“三扇门”（真实困境切入 → 一动四柱主干 → 开放活棱镜）",
        "fate_en": "Human navigation converges on Three Doors (5-min predicament -> 15-min Warp + `THEWAY` -> Open Situational Lenses)",
    },
]

MODULE_TO_ROLE: dict[str, dict[str, str]] = {}
for _mod, _role in SPINE_PERIPHERY_MODULES.items():
    MODULE_TO_ROLE[_mod] = {"role": _role, "lens": "spine"}
for _mod in ARCHIVED_CAPSTONES:
    MODULE_TO_ROLE[_mod] = {"role": "archived-capstone", "lens": "archived"}
for _mod in TRANSVERSE_BRIDGE_MODULES:
    MODULE_TO_ROLE[_mod] = {"role": "transverse-bridge", "lens": "T-common-ground"}
for _cluster in LENS_CLUSTERS:
    for _mod in _cluster["modules"]:
        MODULE_TO_ROLE[_mod] = {"role": "living-lens", "lens": _cluster["id"]}


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def strip_lean_comments(text: str) -> str:
    """Lexically strip `--` and nested `/- ... -/` comments preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def resolve_pkg_lean_files(manifest_entries: list[dict[str, Any]]) -> dict[str, list[Path]]:
    """Assign `.lean` files cleanly across manifest entries with multi-module folder awareness."""
    multi_dirs = Counter(Path(e["source"]).parts[0] for e in manifest_entries)
    out: dict[str, list[Path]] = {}
    for entry in manifest_entries:
        mod = entry["module"]
        rel = Path(entry["source"])
        src_file = LEAN_ROOT / rel
        pkg_top = rel.parts[0]
        if rel.as_posix().startswith("becoming/"):
            out[mod] = [src_file] if src_file.is_file() else []
            continue
        sub_pkg_dir = src_file.with_suffix("")
        if multi_dirs[pkg_top] == 1 and (LEAN_ROOT / pkg_top).is_dir():
            out[mod] = sorted((LEAN_ROOT / pkg_top).rglob("*.lean"))
        elif sub_pkg_dir.is_dir():
            files = [src_file] if src_file.is_file() else []
            files.extend(sorted(sub_pkg_dir.rglob("*.lean")))
            out[mod] = sorted(set(files))
        else:
            out[mod] = [src_file] if src_file.is_file() else []
    return out


def match_pillars(imports: set[str]) -> list[str]:
    hits: list[str] = []
    for p in PILLARS:
        prefixes = p["anchor_prefixes"]
        if any(
            imp == pref or imp.startswith(pref + ".")
            for imp in imports
            for pref in prefixes
        ):
            hits.append(p["id"])
    return hits


def build_snapshot() -> dict[str, Any]:
    require(MANIFEST_PATH.is_file(), f"Missing manifest: {MANIFEST_PATH}")
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    entries: list[dict[str, Any]] = manifest.get("modules", [])
    mod_names = {e["module"] for e in entries}
    top_names = {m.split(".")[0]: m for m in mod_names if "." not in m}

    mod_files = resolve_pkg_lean_files(entries)
    root_candidates: dict[str, set[str]] = defaultdict(set)
    for entry in entries:
        mod = entry["module"]
        pkg_top = Path(entry["source"]).parts[0]
        for fpath in mod_files[mod]:
            frel = fpath.relative_to(LEAN_ROOT)
            root_candidates[fpath.stem].add(mod)
            if not frel.as_posix().startswith("becoming/") and frel.is_relative_to(pkg_top):
                dotted = ".".join(frel.relative_to(pkg_top).with_suffix("").parts)
                root_candidates[dotted].add(mod)
                root_candidates[dotted.split(".")[0]].add(mod)
    file_roots = {k: next(iter(v)) for k, v in root_candidates.items() if len(v) == 1}
    direct_imports: dict[str, set[str]] = {}
    periphery_deps: dict[str, set[str]] = {m: set() for m in mod_names}
    fan_in_counts: Counter[str] = Counter()

    dup_counts: dict[str, int] = {k: 0 for k in DUP_PATTERNS}
    dup_locations: dict[str, list[str]] = {k: [] for k in DUP_PATTERNS}

    for entry in entries:
        mod = entry["module"]
        imps: set[str] = set()
        for fpath in mod_files[mod]:
            raw = fpath.read_text(encoding="utf-8")
            code = strip_lean_comments(raw)
            for line in code.splitlines():
                m = IMPORT_RE.match(line)
                if m:
                    imps.add(m.group(1))
            rel_f = fpath.relative_to(LEAN_ROOT).as_posix()
            if not rel_f.startswith("becoming/"):
                for prim, pat in DUP_PATTERNS.items():
                    matches = pat.findall(code)
                    if matches:
                        dup_counts[prim] += len(matches)
                        dup_locations[prim].append(f"{rel_f} ({len(matches)})")
        direct_imports[mod] = imps
        for imp in imps:
            if imp in mod_names and imp != mod:
                periphery_deps[mod].add(imp)
            else:
                imp_top = imp.split(".")[0]
                target = top_names.get(imp_top) or file_roots.get(imp) or file_roots.get(imp_top)
                if target and target != mod:
                    periphery_deps[mod].add(target)

    for mod, deps in periphery_deps.items():
        for d in deps:
            fan_in_counts[d] += 1

    # Transitive periphery closure for honest pillar reachability
    direct_pillars: dict[str, list[str]] = {
        m: match_pillars(direct_imports[m]) for m in mod_names
    }
    transitive_pillars: dict[str, list[str]] = {}
    for m in mod_names:
        seen = {m}
        stack = [m]
        combined: set[str] = set(direct_pillars[m])
        while stack:
            cur = stack.pop()
            for nxt in periphery_deps.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
                    combined.update(direct_pillars[nxt])
        transitive_pillars[m] = [p["id"] for p in PILLARS if p["id"] in combined]

    module_rows: list[dict[str, Any]] = []
    role_counts: Counter[str] = Counter()
    lens_members: dict[str, list[str]] = defaultdict(list)
    zero_fan_in: list[str] = []

    for entry in entries:
        mod = entry["module"]
        assign = MODULE_TO_ROLE.get(mod, {"role": "unmapped_yet", "lens": "unmapped_yet"})
        role = assign["role"]
        lens_id = assign["lens"]
        fi = int(fan_in_counts[mod])
        if fi == 0:
            zero_fan_in.append(mod)
        role_counts[role] += 1
        lens_members[lens_id].append(mod)
        module_rows.append({
            "module": mod,
            "source": entry["source"],
            "package": entry.get("package"),
            "layer": entry.get("layer"),
            "mathlib": bool(entry.get("mathlib", False)),
            "role": role,
            "lens": lens_id,
            "fan_in": fi,
            "file_count": len(mod_files[mod]),
            "direct_pillars": direct_pillars[mod],
            "transitive_pillars": transitive_pillars[mod],
            "periphery_deps": sorted(periphery_deps[mod]),
        })

    lenses_summary: list[dict[str, Any]] = []
    for cluster in LENS_CLUSTERS:
        cid = cluster["id"]
        c_mods = [r for r in module_rows if r["lens"] == cid]
        p_counts = Counter()
        for r in c_mods:
            for pid in r["transitive_pillars"]:
                p_counts[pid] += 1
        lenses_summary.append({
            "id": cid,
            "en": cluster["en"],
            "zh": cluster["zh"],
            "module_count": len(c_mods),
            "zero_axiom_count": sum(1 for r in c_mods if not r["mathlib"]),
            "mathlib_count": sum(1 for r in c_mods if r["mathlib"]),
            "verified_pillar_coverage": {p["id"]: int(p_counts[p["id"]]) for p in PILLARS if p_counts[p["id"]] > 0},
            "modules": sorted(r["module"] for r in c_mods),
            "razor": cluster["razor"],
            "entry_links": cluster["entry_links"],
        })

    transverse_mods = [r for r in module_rows if r["lens"] == "T-common-ground"]
    tp_counts = Counter()
    for r in transverse_mods:
        for pid in r["transitive_pillars"]:
            tp_counts[pid] += 1

    spine_rows = sorted(
        [r for r in module_rows if r["role"] in ("spine-operational", "spine-constructive")],
        key=lambda r: (-r["fan_in"], r["module"]),
    )
    archived_rows = sorted(
        [r for r in module_rows if r["role"] == "archived-capstone"],
        key=lambda r: (r["fan_in"], r["module"]),
    )

    return {
        "schema_version": 1,
        "architecture": "warp-and-weft-living-lenses",
        "open_set_weft": True,
        "manifest_total_modules": len(entries),
        "role_counts": dict(sorted(role_counts.items())),
        "zero_fan_in_total": len(zero_fan_in),
        "duplicate_primitives": {
            "baseline": DUPLICATE_BASELINE,
            "observed": dup_counts,
            "locations": {k: sorted(v) for k, v in dup_locations.items()},
        },
        "root_tension": {
            "zh": "有限立界（成物·成类·成象·成我） ↔ 无尽因果缘网（流·续·外缘·他者）",
            "en": "Finite Boundary Formation ↔ Unbounded Relational Web",
        },
        "pillars": PILLARS,
        "spine_periphery_backbones": [
            {
                "module": r["module"],
                "role": r["role"],
                "fan_in": r["fan_in"],
                "mathlib": r["mathlib"],
                "direct_pillars": r["direct_pillars"],
            }
            for r in spine_rows
        ],
        "living_lenses": lenses_summary,
        "transverse_bridge": {
            **TRANSVERSE_RAZOR,
            "module_count": len(transverse_mods),
            "modules": sorted(r["module"] for r in transverse_mods),
            "verified_pillar_coverage": {p["id"]: int(tp_counts[p["id"]]) for p in PILLARS if tp_counts[p["id"]] > 0},
        },
        "archived_capstones": [
            {"module": r["module"], "fan_in": r["fan_in"], "source": r["source"]}
            for r in archived_rows
        ],
        "unmapped_yet_modules": sorted(r["module"] for r in module_rows if r["role"] == "unmapped_yet"),
        "taxonomy_consolidation": OLD_TAXONOMY_FOLD,
        "modules": module_rows,
    }


def render_zh(snap: dict[str, Any]) -> str:
    rc = snap["role_counts"]
    dups = snap["duplicate_primitives"]["observed"]
    base = snap["duplicate_primitives"]["baseline"]
    total = snap["manifest_total_modules"]
    lines: list[str] = [
        "# 经纬活镜总览（`LIVING-LENSES`）",
        "",
        "<!-- Generated by tools/research/living_lenses.py --write. Do not hand-edit. -->",
        "",
        "[首页](../../README.zh.md) · [English](LIVING-LENSES.md) · [形式数学核](KERNEL.zh.md) · [快速入门](topics/START-HERE.zh.md) · [现行术语](../../TERMINOLOGY.md) · [智慧内核](daoli/WISDOM-KERNEL.md) · [实验检验](../../TESTS.zh.md) · [研究方向](../../_process/DIRECTION.md)",
        "",
        f"> **一干四柱为经，开放活棱镜为纬，公共桥面贯通其中。** 本文档由 [`tools/research/living_lenses.py`](../../tools/research/living_lenses.py) 直接静态扫描 `periphery-manifest.json`（当前 **{total}** 个活跃扩展域）与全部 `.lean` 实际 `import` 生成，不新建第 `{total + 1}` 个包装包，不触碰核心哈希，只把真实结构照亮。",
        "",
        "## 1. 三扇门入口（按你的来意走进来）",
        "",
        "1. **第一扇门 · 5 分钟真实困境切入：** 先看具体故事与实证反例，不背术语——[《快速入门》](topics/START-HERE.zh.md) · [《来自外部的案例》](../../_process/A-CASE-FROM-OUTSIDE.md) · 10 秒运行 `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`（[`tools/daoli.py`](../../tools/daoli.py)）。",
        "2. **第二扇门 · 15 分钟数学与哲学脊梁（经轴）：** 下方第 2 节用「一动 → 四柱 × 阻/构」收拢全仓不可约数学核，并与公开伦理立场 [`THEWAY.md`](../../THEWAY.md) 隔着 `独 ⊭` 并立（细节见 [`KERNEL.zh.md`](KERNEL.zh.md)）。",
        "3. **第三扇门 · 按你的领域或传统挑一面活棱镜（纬轴）：** 下方第 4 节按真实困境切入，直接看到每个领域独有的载体眼睛、依赖母理与失败墙（[`CROSSWALK.md`](results/atlas/CROSSWALK.md) · [`TESTS.zh.md`](../../TESTS.zh.md)）。",
        "",
        "## 2. 经轴：一动生四柱 × 阻/构对偶 × 二不推",
        "",
        f"- **根本一动（`一动`）：** **{snap['root_tension']['zh']}**。立界（成物·成类·成象·成我）是生命与认知得以成立的前提；但任何有限之界，必把更大的因果网留在界外。",
        "- **数学核三阶载体：** **素核**（`Becoming.Kernel.*`，`0` 公理 `Init`）→ **算核**（`OperationalSpace`、`ProbabilityCore`、`QuantumOperatorLayer`，Mathlib 连续/非对易分析）→ **构策**（`ConstructiveSynthesis` 7 支柱，正交横贯四柱的构造面）。",
        "- **高扇入脊梁扩展域（静态实扫扇入）：** "
        + " · ".join(
            f"`{b['module']}` (`fan-in={b['fan_in']}`, {'Mathlib' if b['mathlib'] else '0-ax'})"
            for b in snap["spine_periphery_backbones"]
        ),
        "",
        "| 四母理（经柱） | 生成一转 | 阻 ⊥（不可逾越之墙） | 构 ⊤（可执行的协同与保续） | 素核/算核锚点 |",
        "|---|---|---|---|---|",
    ]
    for p in snap["pillars"]:
        anchors = ", ".join(f"`{a}`" for a in p["zero_ax_core"][:3] + p["op_and_constructive"][:2])
        lines.append(
            f"| **{p['id']} · {p['zh']}** | {p['turning_zh']} | {p['block_zh']} | {p['construct_zh']} | {anchors} |"
        )
    lines.extend([
        "",
        "- **关于 `二不推（验 ⊭ / 独 ⊭）` 的准确位置：** 在数学公理上，[`FinitePrefixFirewall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean)（`验 ⊭`）与 [`ParamIndep.cannot_entail`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)（`独 ⊭`）皆是 **`P1` 观与盲（`Closed.cannot_entail`）** 在“时间前缀纤维”与“评价参数纤维”上的两条直接推论——让优化器失明的同一个几何盲区，在时间轴上给出科学谦卑，在价值轴上给出伦理谦卑；在认识论与规范护栏上，这两条推论被置顶为最高大门，守卫 [`THEWAY.md`](../../THEWAY.md) 的自由立向。",
        "",
        "## 3. 结束七套旧分类打架（一核两轴正交收束）",
        "",
        "全仓不再平行叠放互不统属的多套总目：认识论分界归 **`三域·二不推·公`**（[`TERMINOLOGY.md`](../../TERMINOLOGY.md)），动力学本质归 **经轴（一动·四柱）**，领域与跨文明对话归 **纬轴（开放活棱镜）**。",
        "",
        "| 既往并行分类 | 经纬活镜下的准确归位与去留 |",
        "|---|---|",
    ])
    for row in snap["taxonomy_consolidation"]:
        lines.append(f"| {row['old_system']} | {row['fate_zh']} |")

    lines.extend([
        "",
        "## 4. 纬轴：开放情境棱镜（独见四底牌 + 公共桥面 `公 ⇄`）",
        "",
        f"当前活跃 `periphery-manifest.json` 共 **{total}** 域：`spine={rc.get('spine-operational', 0) + rc.get('spine-constructive', 0)}` · `living-lens={rc.get('living-lens', 0)}`（暂聚 `6` 组，**表列永远敞开，拒绝封死为固定学科抽屉**）· `transverse-bridge={rc.get('transverse-bridge', 0)}` · `archived-capstone={rc.get('archived-capstone', 0)}` · `unmapped_yet={rc.get('unmapped_yet', 0)}`。",
        "",
        "每一面活棱镜必须交出**四张底牌（独见剃刀）**：*(1) 本域真问 · (2) 不可约载体独见 · (3) 静态 `import` 实证所映母柱 · (4) 与主干相分及 `TESTS.md` 失败墙*。",
        "",
    ])

    for lens in snap["living_lenses"]:
        rz = lens["razor"]
        cov = ", ".join(f"{k}:{v}" for k, v in lens["verified_pillar_coverage"].items()) or "none"
        links = " · ".join(f"[{lbl}]({href})" for href, lbl in lens["entry_links"])
        mods_preview = ", ".join(f"`{m}`" for m in lens["modules"][:8])
        if len(lens["modules"]) > 8:
            mods_preview += f" 等共 **{lens['module_count']}** 域"
        lines.extend([
            f"### {lens['zh']}（`{lens['id']}` · `{lens['module_count']}` 域：`{lens['zero_axiom_count']}` 零公理 / `{lens['mathlib_count']}` Mathlib）",
            "",
            f"- **① 本域真问：** {rz['native_predicament_zh']}",
            f"- **② 不可约载体独见：** {rz['irreducible_carrier_zh']}",
            f"- **③ 实扫所映母柱（静态 `import` 计数）：** `{cov}`（覆盖域：{mods_preview}）",
            f"- **④ 相分与失败墙：** {rz['divergence_and_walls_zh']}",
            f"- **直接入口：** {links}",
            "",
        ])

    tb = snap["transverse_bridge"]
    tb_cov = ", ".join(f"{k}:{v}" for k, v in tb["verified_pillar_coverage"].items()) or "none"
    lines.extend([
        f"### 横贯一切的公共桥面：{tb['zh']}（`{tb['module_count']}` 域）",
        "",
        f"- **① 真问：** {tb['native_predicament_zh']}",
        f"- **② 独见介质：** {tb['irreducible_carrier_zh']}",
        f"- **③ 实扫所映母柱：** `{tb_cov}`（" + ", ".join(f"`{m}`" for m in tb["modules"]) + "）",
        f"- **④ 相分与防火墙：** {tb['divergence_and_walls_zh']}",
        "- **直接入口：** [`WISDOM-KERNEL.md`](daoli/WISDOM-KERNEL.md) · [`DAOLI-ROSETTA.md`](daoli/DAOLI-ROSETTA.md) · [`CROSSWALK.md`](results/atlas/CROSSWALK.md)",
        "",
        "## 5. 净减法账本与反膨胀准入门槛",
        "",
        f"- **当前实扫现状（`EXACT_LEAN=0`）：** `periphery-manifest.json` 共有 **{snap['zero_fan_in_total']}** 个 `fan-in = 0` 叶子（其中历史汇总壳 `archived-capstone` 共 **{len(snap['archived_capstones'])}** 个："
        + ", ".join(f"`{a['module']}`(`fi={a['fan_in']}`)" for a in snap["archived_capstones"])
        + "；保留历史与 SHA-256 验凭不强删，但移出数学脊梁视野）。",
        f"- **重复原语棘轮基线（非 Becoming 核心 `.lean` 声明数，只许降不许升）：** `FiberSplit = {dups['FiberSplit']}/{base['FiberSplit']}` · `ParamIndep = {dups['ParamIndep']}/{base['ParamIndep']}` · `FinitePrefix* = {dups['FinitePrefix']}/{base['FinitePrefix']}`。由 `test_living_lenses.py` 强制锁定，随 `WM7`/`KD1`/后续折叠逐步消零。",
        f"- **Rule 2 未知保留区（`unmapped_yet`）：** 当前 `{len(snap['unmapped_yet_modules'])}` 域。未来未归类探索先诚实静置在此，不乱并、不静默删除。",
        "- **新建工作“三问准入门槛”（新增包前必须先答一问）：** *(a) 把四柱中某一柱削得更尖？* *(b) 带来现有棱镜没有的不可约载体与真实辨认眼？* *(c) 拿非自造的外部真实反例撞破现有假设？* —— 三者皆非，直接并入既有棱镜或向下折叠进 [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean)。",
        "",
    ])
    return "\n".join(lines)


def render_en(snap: dict[str, Any]) -> str:
    rc = snap["role_counts"]
    dups = snap["duplicate_primitives"]["observed"]
    base = snap["duplicate_primitives"]["baseline"]
    total = snap["manifest_total_modules"]
    lines: list[str] = [
        "# Warp & Weft Living Lenses (`LIVING-LENSES`)",
        "",
        "<!-- Generated by tools/research/living_lenses.py --write. Do not hand-edit. -->",
        "",
        "[Home](../../README.md) · [中文](LIVING-LENSES.zh.md) · [Formal Kernel](KERNEL.md) · [Start Here](topics/START-HERE.md) · [Terminology](../../TERMINOLOGY.md) · [Wisdom Kernel](daoli/WISDOM-KERNEL.md) · [Tests](../../TESTS.md) · [Direction](../../_process/DIRECTION.md)",
        "",
        f"> **One generative tension, four irreducible mathematical pillars (the Warp), open situational toolboxes (the Weft), joined by one open common ground.** Generated directly by [`tools/research/living_lenses.py`](../../tools/research/living_lenses.py) scanning `periphery-manifest.json` (**{total}** active domains) and actual Lean `import` graphs—adding `+0` wrapper packages and keeping all sealed receipts intact.",
        "",
        "## 1. Three Doors In (Enter From Your Question)",
        "",
        "1. **Door 1 · 5-Min Concrete Predicament:** Zero-jargon stories, empirical failures, and live guard—[`START-HERE.md`](topics/START-HERE.md) · [`A-CASE-FROM-OUTSIDE.md`](../../_process/A-CASE-FROM-OUTSIDE.md) · `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed` ([`tools/daoli.py`](../../tools/daoli.py)).",
        "2. **Door 2 · 15-Min Mathematical & Philosophical Spine (The Warp):** Section 2 below condenses the irreducible backbone (`1 Tension -> 4 Pillars x Block/Construct`), standing cleanly beside normative [`THEWAY.md`](../../THEWAY.md) across `独 ⊭` ([`KERNEL.md`](KERNEL.md)).",
        "3. **Door 3 · Pick a Situational Lens (The Weft):** Section 4 groups domain toolkits by live problem rather than rigid academic departments, surfacing each lens's irreducible carrier eye, real import-verified pillars, and failure walls ([`CROSSWALK.md`](results/atlas/CROSSWALK.md) · [`TESTS.md`](../../TESTS.md)).",
        "",
        "## 2. The Warp: One Root Tension -> Four Pillars x Block/Construct x Dual Gates",
        "",
        f"- **Root Tension (`一动`):** **{snap['root_tension']['en']}**. Boundary-cutting makes things, life, and observers possible—yet every finite boundary leaves a wider web of causes outside.",
        "- **Three Carrier Tiers:** **Relational Core** (`Becoming.Kernel.*`, `0` axioms `Init`) -> **Operational Core** (`OperationalSpace`, `ProbabilityCore`, `QuantumOperatorLayer`, Mathlib analysis) -> **Constructive Dual** (`ConstructiveSynthesis`, running orthogonally across all four pillars).",
        "- **High-Fan-In Extended Backbones (live scan):** "
        + " · ".join(
            f"`{b['module']}` (`fan-in={b['fan_in']}`, {'Mathlib' if b['mathlib'] else '0-ax'})"
            for b in snap["spine_periphery_backbones"]
        ),
        "",
        "| Four Pillars (Warp) | Generative Turning | Block (`阻 ⊥`) | Construct (`构 ⊤`) | Primary Anchors |",
        "|---|---|---|---|---|",
    ]
    for p in snap["pillars"]:
        anchors = ", ".join(f"`{a}`" for a in p["zero_ax_core"][:3] + p["op_and_constructive"][:2])
        lines.append(
            f"| **{p['id']} · {p['en']}** | {p['turning_en']} | {p['block_en']} | {p['construct_en']} | {anchors} |"
        )
    lines.extend([
        "",
        "- **Exact Seat of the Dual Non-Entailments (`验 ⊭` / `独 ⊭`):** Mathematically, [`FinitePrefixFirewall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean) (`验 ⊭`) and [`ParamIndep.cannot_entail`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) (`独 ⊭`) are both one-line corollaries of **`P1` (`Closed.cannot_entail`)** evaluated on the time-prefix fiber and the stance-parameter fiber respectively. The exact same quotient blindness that blinds optimizers yields scientific humility on time fibers and ethical humility on value fibers; epistemically and ethically, both sit at the very top guarding [`THEWAY.md`](../../THEWAY.md).",
        "",
        "## 3. Ending Overlapping Top-Level Taxonomies",
        "",
        "All older top-level lists converge cleanly onto one orthogonal coordinate system: **Epistemic Guardrail (`三域 · 二不推 · 公`)** in [`TERMINOLOGY.md`](../../TERMINOLOGY.md) × **Dynamical Warp (`1 Tension · 4 Pillars`)** × **Open Situational Weft (`Living Lenses`)**.",
        "",
        "| Legacy Taxonomy | Exact Resolution in Warp & Weft |",
        "|---|---|",
    ])
    for row in snap["taxonomy_consolidation"]:
        lines.append(f"| {row['old_system']} | {row['fate_en']} |")

    lines.extend([
        "",
        "## 4. The Weft: Open Situational Lenses & Irreducible Carrier Razor",
        "",
        f"Current `periphery-manifest.json` count: **{total}** active domains (`spine={rc.get('spine-operational', 0) + rc.get('spine-constructive', 0)}` · `living-lens={rc.get('living-lens', 0)}` across 6 open situational clusters · `transverse-bridge={rc.get('transverse-bridge', 0)}` · `archived-capstone={rc.get('archived-capstone', 0)}` · `unmapped_yet={rc.get('unmapped_yet', 0)}`).",
        "",
        "Every top-level lens earns its seat via four non-negotiable cards (**Irreducible Carrier Razor**): *(1) Native Predicament · (2) Irreducible Carrier Structure beyond bare `Becoming.Kernel.*` · (3) Static Import-Verified Spine Pillars · (4) Divergence & Failure Walls (`TESTS.md`)*.",
        "",
    ])

    for lens in snap["living_lenses"]:
        rz = lens["razor"]
        cov = ", ".join(f"{k}:{v}" for k, v in lens["verified_pillar_coverage"].items()) or "none"
        links = " · ".join(f"[{lbl}]({href})" for href, lbl in lens["entry_links"])
        mods_preview = ", ".join(f"`{m}`" for m in lens["modules"][:8])
        if len(lens["modules"]) > 8:
            mods_preview += f" (+{lens['module_count'] - 8} more; **{lens['module_count']}** total)"
        lines.extend([
            f"### {lens['en']} (`{lens['id']}` · `{lens['module_count']}` domains: `{lens['zero_axiom_count']}` 0-ax / `{lens['mathlib_count']}` Mathlib)",
            "",
            f"- **1. Native Predicament:** {rz['native_predicament_en']}",
            f"- **2. Irreducible Carrier:** {rz['irreducible_carrier_en']}",
            f"- **3. Verified Spine Pillar Coverage (static imports):** `{cov}` ({mods_preview})",
            f"- **4. Divergence & Failure Walls:** {rz['divergence_and_walls_en']}",
            f"- **Entry Points:** {links}",
            "",
        ])

    tb = snap["transverse_bridge"]
    tb_cov = ", ".join(f"{k}:{v}" for k, v in tb["verified_pillar_coverage"].items()) or "none"
    lines.extend([
        f"### Transverse Bridge Across All Lenses: {tb['en']} (`{tb['module_count']}` domains)",
        "",
        f"- **1. Native Predicament:** {tb['native_predicament_en']}",
        f"- **2. Irreducible Medium:** {tb['irreducible_carrier_en']}",
        f"- **3. Verified Spine Pillar Coverage:** `{tb_cov}` (" + ", ".join(f"`{m}`" for m in tb["modules"]) + ")",
        f"- **4. Divergence & Firewalls:** {tb['divergence_and_walls_en']}",
        "- **Entry Points:** [`WISDOM-KERNEL.md`](daoli/WISDOM-KERNEL.md) · [`DAOLI-ROSETTA.md`](daoli/DAOLI-ROSETTA.md) · [`CROSSWALK.md`](results/atlas/CROSSWALK.md)",
        "",
        "## 5. Subtraction Ledger & Anti-Bloat Admission Gate",
        "",
        f"- **Live Topology Reality:** **{snap['zero_fan_in_total']}** modules have `fan-in = 0` in `periphery-manifest.json`; **{len(snap['archived_capstones'])}** historical shells/capstones are explicitly separated as `archived-capstone` ("
        + ", ".join(f"`{a['module']}`(`fi={a['fan_in']}`)" for a in snap["archived_capstones"])
        + ") rather than displayed as mathematical spine.",
        f"- **Duplicate-Primitive Ratchet (non-`Becoming` `.lean` files; monotonic non-increasing):** `FiberSplit = {dups['FiberSplit']}/{base['FiberSplit']}` · `ParamIndep = {dups['ParamIndep']}/{base['ParamIndep']}` · `FinitePrefix* = {dups['FinitePrefix']}/{base['FinitePrefix']}`.",
        f"- **Rule 2 `unmapped_yet` Reserve:** currently `{len(snap['unmapped_yet_modules'])}` domains.",
        "- **Three-Question Admission Gate:** Before adding any future Lean package, state which single contribution it makes: *(a) sharpens P1–P4 directly*, *(b) contributes an irreducible carrier or empirical recognition eye*, or *(c) confronts existing premises with a non-synthetic external counterexample*—otherwise fold downward into [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) or merge into an existing lens.",
        "",
    ])
    return "\n".join(lines)


def write_or_check(write: bool) -> int:
    snap = build_snapshot()
    json_text = json.dumps(snap, ensure_ascii=False, indent=2) + "\n"
    zh_text = render_zh(snap)
    en_text = render_en(snap)
    targets = [
        (OUT_JSON, json_text),
        (OUT_ZH, zh_text),
        (OUT_EN, en_text),
    ]
    if write:
        for path, content in targets:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        print(
            json.dumps(
                {
                    "status": "written",
                    "manifest_total_modules": snap["manifest_total_modules"],
                    "role_counts": snap["role_counts"],
                    "duplicate_primitives": snap["duplicate_primitives"]["observed"],
                },
                ensure_ascii=False,
            )
        )
        return 0

    mismatches: list[str] = []
    for path, content in targets:
        if not path.is_file() or path.read_text(encoding="utf-8") != content:
            mismatches.append(path.relative_to(ROOT).as_posix())
    require(not mismatches, f"Stale generated living-lenses outputs: {mismatches}")
    print(
        json.dumps(
            {
                "status": "ok",
                "manifest_total_modules": snap["manifest_total_modules"],
                "role_counts": snap["role_counts"],
                "duplicate_primitives": snap["duplicate_primitives"]["observed"],
            },
            ensure_ascii=False,
        )
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    args = ap.parse_args()
    return write_or_check(write=args.write)


if __name__ == "__main__":
    raise SystemExit(main())
