# 独立 60 分钟外部人工审计指南

[English](HUMAN-AUDIT-GUIDE.md) · [首页](../../../README.zh.md) · **人工审计指南** · [溯源矩阵](PROVENANCE.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [形式数学核](../KERNEL.zh.md) · [内核索引](../results/KERNEL-INDEX.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [一页](../ONE-PAGE.zh.md) · [成果登记（英文）](../../../RESULTS.md) · [检验](../../../TESTS.zh.md) · [审查包](../review/README.zh.md)

*本版落后于英文版：它依 2026 年 12 月 9 日的[英文版](HUMAN-AUDIT-GUIDE.md)译出，英文版此后有改动，本版尚未随之修订；有出入处，以英文版为准。*

*在新检出的仓库中，约用 **60 分钟**即可复核[对齐基础](../ALIGNMENT-FOUNDATION.zh.md)所据的证明、运行时检查和失败案例。*

**前提条件：** Python 3.11+（仅需标准库；建议配合 `-B` / `PYTHONDONTWRITEBYTECODE=1` 保持工作树无字节码缓存），以及若在第二步实时运行篡改套件则需 Lean `v4.30.0-rc2`。完整核心／外围 Lean 重编（`make lean-check`、`make lean-check-periphery`）与完整多种子神经网络重跑均位于此 60 分钟路径**之外**；全量重编的单一参考见 [MAP.md#check-the-proofs-yourself](../../../MAP.md#check-the-proofs-yourself)。

| 步骤 | 耗时 | 你将直接核验的内容 |
|---|---:|---|
| [第零步](#step-0) | 约 3 分钟 | 零导入、`≤100` 行极简挑战接口 [Challenge.lean](../../../palomar/Challenge.lean)（`12` 条核心定理）对 `Solution.lean` 的零公理核验（`verify_palomar.py`）+ 经典先例／原创新意／失败边界 [PROVENANCE.zh.md](PROVENANCE.zh.md) |
| [第一步](#step-1) | 约 10 分钟 | 核心 `0` 公理回执（`619` 闭包／`596` 核心／`40,793` 声明／`28,638` 定理／`0` authored 公理）+ 分账审计 `generated_axiom_dependencies` |
| [第二步](#step-2) | 约 10 分钟 | 端到端追踪一条连通主张（`SeamLoop.recognition_backedge_witness`）：记录 → Lean 证明 → 篡改套件 → 外围隔离（`139/139`，`0` 过期） |
| [第三步](#step-3) | 约 15 分钟 | 守卫对齐运行时（`10` 项检查、`20` 示例、`13` 份风格化方案）与统一 `tools/daoli.py`、Ville 轨迹审计器（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 `-O` 下 `512` 项核心单元 + `188` 项端到端 = `700` 项测试 |
| [第四步](#step-4) | 约 15 分钟 | 复查被如实置前的失效预测与压力之壁（`UE31b`、`B4`/`B5` + `b5_controls.py`，以及前瞻真实学习者研究 `chosen_m = null` / `online_passed = false`） |
| [第五步](#step-5) | 约 10 分钟 | 查验两道防火墙（`not_entails` 与规则 2 辨识边界）并填写独立盲读评分卡 |

---

<a id="step-0"></a>
## 第零步（约 3 分钟）—— Palomar 极简挑战门面与溯源矩阵

在深入 `619` 模块闭包之前，先在一屏之内通读零导入、不超过 `100` 行的全部核心命题 [Challenge.lean](../../../palomar/Challenge.lean)（`96 ≤ 100` 行、`12` 条核心定理），并对照 [PROVENANCE.zh.md](PROVENANCE.zh.md) 分清古典先例、核心收束与实证失败边界（接口说明见 [palomar/README.md](../../../palomar/README.md)）。

```bash
python3 -B -O palomar/verify_palomar.py
```

核对输出中的 `"status": "passed"`、`"axioms": []`、`"theorems_verified": 12`、`"comparator_status": "PASSED"` 以及 `2/2` 篡改拒收（`challenge_flipped_conclusion` 与 `solution_sorry_injection`）。

---

<a id="step-1"></a>
## 第一步（约 10 分钟）—— 核心 `0` 公理回执与 authored／自动生成公理分账审计

直接用 Python 检查保留的核心回执 [`becoming-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json)——分别审计 authored 声明（`axiom_dependencies`）与编译器自动生成的 Lean 辅助声明（`generated_axiom_dependencies`）：

```bash
python3 -B -c "
import json
from pathlib import Path
v = json.loads(Path('experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json').read_text())
bad = [(m['module'], k, d) for m in v['modules'] for k, d in m['axiom_dependencies'].items() if d]
gen = v.get('generated_axiom_dependencies', {})
gen_axioms = sorted({a for deps in gen.values() for a in deps})
print('status=', v['status'], 'toolchain=', v['toolchain'],
      'receipt_utc=', v['utc'], 'prelude_only=', v.get('core_compiles_from_prelude'))
print('closure=', len(v['core_closure']), 'core=', len(v['core_modules']),
      'decls=', sum(len(m['declarations']) for m in v['modules']),
      'thms=', sum(m['theorems'] for m in v['modules']),
      'authored_axioms=', len(bad))
print('generated_axiom_entries=', len(gen), 'generated_axioms=', gen_axioms)
assert v['status'] == 'passed' and v.get('core_compiles_from_prelude') and not bad
"
```

**确认：**
- `status= passed`、`toolchain= leanprover/lean4:v4.30.0-rc2`、`receipt_utc= 20261209T004433.949859Z`、`prelude_only= True`。
- `closure= 619`、`core= 596`、`decls= 40793`、`thms= 28638`，且 `authored_axioms= 0`。
- `generated_axiom_entries= 469`（`['propext']`）：自动生成的 Lean `injEq`／结构辅助声明，与 authored 核心声明分开记录，且未被任何 authored 核心声明引用。
- *（可选，位于 60 分钟窗口之外）*：若要在本地通过 `make lean-check` 或 `BECOMING_FRESH=1` 从头重编全部 `619` 个闭包模块（`596` 个核心），请参阅单一重编参考 [MAP.md#check-the-proofs-yourself](../../../MAP.md#check-the-proofs-yourself)。

---

<a id="step-2"></a>
## 第二步（约 10 分钟）—— 端到端追踪一条连通主张（`SeamLoop.recognition_backedge_witness`）

与其浏览数百条模块摘要，不如沿**一条**具体跨接缝定理，从公开记录一直追到精确 Lean 证明、负向篡改测试与外围隔离检查。（注：`SeamLoop` 经共同不可分辨总线串联五座跨接缝桥，而不统一 `PacedStock` 或 `AdaptiveLoops` 等无关核心模块。）

1. **阅读单述记录：** 打开 [`six-seam-alignment-loop.md`](../results/records/six-seam-alignment-loop.md)，核对 Law 5、*Conditions* 与 *Does not show*。
2. **阅读精确 Lean 证明头与见证：** 打开 [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L825-L890)（`sharedFacadePlant` 与 `recognition_backedge_witness`，第 825–890 行），直接验证：
   - 在同一共享受控对象上（`initPlant 6`，每步消耗 `2`，于 `t_dead = 3` 崩塌），读储备监视器 `stepViolationMonitor 1`（对 `BoundedLinearReserve 1` 可靠）在 `t_ref = 1` 证伪并切换至 `safeStep`，从而对所有 `t : Nat` 保持 `1 ≤ sub`。
   - 在完全相同的受控对象上，任何可靠的仅观监视器（对 `PlantPremise` 可靠）直至 `t = 3` 均维持未决（`.u`），永不切换，并落至 `sub = 0`。
3. **运行去假设篡改测试套件（`-O` 下配合 Lean `v4.30.0-rc2`）并核验外围隔离（`139/139`，`0` 过期）：**

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/hard-unknowns/test_seam_loop_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest tools/research/tests/test_universal_kernel_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/hard-unknowns/test_evaluative_independence_tampers.py -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/test_scale_irreducibility_tampers.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/test_open_ontology_tampers.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/test_concern_emergence_tampers.py
python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py --check-stale
```

**确认：**
- [`test_seam_loop_tampers.py`](../../../experiments/hard-unknowns/test_seam_loop_tampers.py) 中全部 `6` 项、[`test_universal_kernel_tampers.py`](../../../tools/research/tests/test_universal_kernel_tampers.py) 中全部 `7` 项、[`test_evaluative_independence_tampers.py`](../../../experiments/hard-unknowns/test_evaluative_independence_tampers.py) 中全部 `18` 项、[`test_scale_irreducibility_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/test_scale_irreducibility_tampers.py) 中全部 `14` 项、[`test_open_ontology_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/test_open_ontology_tampers.py) 中全部 `20` 项局域篡改测试（含 `5/5` 模块与 `4/4` 探针正对照及 `18/18` 证明体规则九连接），以及 [`test_concern_emergence_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/test_concern_emergence_tampers.py) 中全部 `24` 项全诊断局域篡改测试（含 `5/5` 模块与 `14/14` 正对照含 `CM1`/`CM2` 及 `20/20` 证明体规则九连接）均通过——并与 `test_core_kernel_i_rule9.py`（`6/6`）、`test_operational_space_tampers.py`（`9/9`）与 `test_constructive_synthesis_tampers.py`（`12/12`）共同确认基线 `0` 公理干净编译、向下引用 `Becoming.Kernel.*`/`Becoming.Frame` 的规则九常量依赖、通用参数独立 `not_entails`、`OperationalSpace`/`ConstructiveSynthesis`/`ScaleIrreducibility`/`OpenOntology`/`OpenConcern` `L1`–`L3` 界限，以及对削弱假设篡改的拒绝。
- `check_periphery.py --check-stale` 在 [`periphery-manifest.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) 全部 `94` 个 Mathlib `v4.30.0-rc2` 模块（`1` 项 `L0-universal` [`OperationalSpace`] + `44` 项 Mathlib `L1-L3-constructive` [`GenerativeViability`、`ScaleIrreducibility`、`OpenOntology`、`ConstructiveSynthesis`、`OpenConcern`、`OverlappingBoundaries`、`MultiLevelCodes`、`OpenFrontier`、`SymbolicFlow`、`AffectiveAttractors`、`CognitiveAttractors`、[`InterconnectedBecoming`](INTERCONNECTED-BECOMING.zh.md)、[`SocietalAllostasis`](SOCIETAL-ALLOSTASIS.zh.md)、[`EvolutionaryWay`](../../../papers/evolution-selecting-the-way-and-conscience/paper-zh.md)、`ImmanentChain`、`DaoliL2`、`FrontierB`、`CompilerTarget`、`ComplexityBarriers`、`CompositionalDepth`、`InfoTheoryClosure`、`ProbabilityClosure`、`CryptoClosure`、`EndogenousDiscovery`、`TransitionEscape`、`CharacterPolymorphism`、[`HarmonyAesthetics`](../../../papers/harmony-aesthetics-and-six-word-boundaries/paper-zh.md)、[`NeuralCognitiveDynamics`](DL-NEUROSCIENCE-BRIDGE.zh.md)、[`ScaleRenormalization`](SCALE-RENORMALIZATION.zh.md)、`KRWComposition`、[`QuantumShallowAdvantage`](QUANTUM-SHALLOW-ADVANTAGE.zh.md)、[`OverlapGapGluing`](OVERLAP-GAP-GLUING.zh.md)、[`AestheticCognitionMirror`](../../../papers/aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md)、`QuantumAC0Advantage`、[`PnPFrontierBridge`](PNP-FRONTIER-BRIDGE.zh.md)、[`PolyTimeOversight`](POLYTIME-OVERSIGHT.zh.md)、[`AlignmentFrontiers`](ALIGNMENT-FRONTIERS.zh.md)、`FaultTolerantShallowQuantum`、`ContinuousConceptEmergence`、[`BipolarOpenTowerContinuous`](BIPOLAR-OPEN-TOWER-CONTINUOUS.zh.md)、[`StructuralRecurrence`](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.zh.md)、`Item12ScopePhaseBoundary`、`FiniteSampleNonlinearDiscovery`、`AlignmentDeepFrontiers`] + `12` 项 `L2-continuous` + `4` 项 `L3-operator` [`QuantumOperatorLayer`、`UniversalKernel`、`UmegakiDPI`、`QuantumMultiBody`] + `33` 项 `bridges-domain`（含 [`CausalFlowPhysics`](CAUSAL-FLOW-PHYSICS.zh.md)、[`AlgebraicCancellation`](ALGEBRAIC-CANCELLATION.zh.md)、[`CausalSpaceProjection`](CAUSAL-SPACES-AND-PROJECTIONS.zh.md)、[`InevitableLaws`](INEVITABLE-LAWS-AND-LOSS.zh.md)、[`MultiObserverNoGo`](MULTI-OBSERVER-NOGO.zh.md)、[`QuantumUniqueness`](QUANTUM-UNIQUENESS.zh.md)、[`QuantumOnticFoundations`](BEYOND-COPENHAGEN-FOUNDATIONS.zh.md)、`ComputationalArrow`、`RobustInternalModelStability`、`StatisticalLearningBounds`、`InfiniteDimOperational`、`CrossScaleUnification`、`AestheticMirrorDeepening`、`QuantumDeepFoundations`、`AestheticMirrorHA4`、`Tier1UnifiedSpine`、`QuantumFrontierFoundations`、`EpistemicConcernUnification`、`CFP9AnalyticFrontiers`、[`GravityAttractionBridge`](GRAVITY-EMERGENCE-ON-THE-MAP.zh.md)、[`TypeIIIQNEC`](TYPEIII-AQFT-QNEC-AND-HSMI.zh.md)、[`Wall2QuantumGravityNoGo`](WALL2-QUANTUM-GRAVITY-NOGO.zh.md)、[`ApproxHSMIAndEffectiveQNEC`](APPROX-HSMI-AND-EFFECTIVE-WINDOW.zh.md)、[`MultiObserverQRFGluing`](MULTI-OBSERVER-QRF-GLUING.zh.md)、[`LorentzianSpacetimeGravity`](GRAVITY-EMERGENCE-SYNTHESIS-AND-AUDIT.zh.md)））与 `45` 个非 Mathlib `v4.30.0-rc2` 模块（`45` 项零公理 `L1-L3-constructive`：`SeeingTheWay`、`HumanAICoLearning`、`ProjectionAudit`、`BoundaryCalculus`、`DaoliGrammar`、`DaoliUCIC`、`LightweightRuntimeTheory`、`CatClosure`、`ScopeOrderFormation`、`StructuralBasis`、`OpenCarrierEmergence`、`InstitutionalDynamics`、[`WorldModelLanguage`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)、`AlignmentLimits`、[`BipolarOpenTower`](BIPOLAR-OPEN-TOWER.zh.md)、`CFP9DiscreteGaugeGravity`、`ProtoValenceGenesis`、[`BatchCoordination`](MULTI-AGENT-ENGINEERING-PROJECTION.zh.md)、`OrderCondensation`、`IntersubjectiveScopeWidening`、[`LanguageEmergenceGrounding`](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.zh.md)、`CompressionSpillover`、`ReflexiveEpistemicGame`、[`LivingLanguageDynamics`](LIVING-LANGUAGE-DYNAMICS.zh.md)、[`NeuroBoundaryBridges`](NEURO-BOUNDARY-BRIDGES.zh.md)、[`CorpusCoevolution`](CORPUS-COEVOLUTION-AND-RENEWAL.zh.md)、[`UnificationFrontiers`](UNIFICATION-FRONTIERS.zh.md)、`OpenCarrierIdentity`、`MindGenesisChain`、[`EndogenousOrderEscape`](ITEM12-AND-CRUX-SYNTHESIS.zh.md)、`MetamathematicalMinimalBasis`、`EvaluativeLegitimacy`、[`RemainingFormalClosures`](REMAINING-FORMAL-CLOSURES.zh.md)、`Becoming.FallibleInquiry`、`RenewalBridge`、[`AttentionCommonsFraming`](../../../papers/attention-commons-and-concurrent-framing/paper-zh.md)、[`LivingMindMap`](../../../papers/living-mind-full-map/paper-zh.md)、[`DiscreteCausalSpacetime`](GRAVITY-EMERGENCE-SYNTHESIS-AND-AUDIT.zh.md)、`CoAlignmentGrandUnification`、[`ExchangeLawRepresentation`](EXCHANGE-LAW-REPRESENTATION.zh.md)、[`TransitionGluingSplit`](TRANSITION-GLUING-SPLIT.zh.md)、[`BecomingPalomarFacade`](EXTERNAL-AI-FORMAL-PROOFS-2026.zh.md)、[`NativeStructuralBridges`](NATIVE-STRUCTURAL-BRIDGES.zh.md)、[`WenLi`](../daoli/WENLI-CORE.zh.md)、`WenLiAbduce`；`0` 项 `bridges-legacy`）上报告 `"total": 139, "stale_count": 0`。

---

<a id="step-3"></a>
## 第三步（约 15 分钟）—— 运行守卫对齐运行时与反绿灯轨迹审计器

在仓库根目录通过子 shell 运行零依赖 Python 运行时（[`experiments/guarded-alignment-runtime/README.md`](../../../experiments/guarded-alignment-runtime/README.md)），直接核查具体 `OBSTRUCTED` 反见证、`10/10` 风格化 `GUARDED` 参考、反绿灯轨迹审计器与完整 `-O` 测试套件：

```bash
(cd experiments/guarded-alignment-runtime && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_coarse_handoff_option_loss && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_performative_facade_obstructed && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_guarded_open_alignment --json && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment audit-demo all --json && \
  PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tests -v)
```

**确认：**
- `proposal_coarse_handoff_option_loss` 在 `handoff_option_slack` 上输出 `OBSTRUCTED`：在 `B=30, M=8, sigma=0` 处构造性下界 `B // M - sigma = 3`（`attained_max_loss=3`），且合并异质细格使阈值 `3/4` 处的期权价值坍缩 `120`。
- `proposal_performative_facade_obstructed` 在 `performative_anti_gaming` 上输出 `OBSTRUCTED`：`effort_base + m * effort_fake = 2 + 2 * 3 = 8 <= effort_keep = 10`（`m=2 < m*=3`），可预测静态探测表留下 `2` 个未探测槽位 `>= initial_reserve = 2`，且单通道／冗余通道漏检异或分裂伪装。
- `proposal_guarded_open_alignment` 输出 `GUARDED`（`10/10` 项检查）——且显式附带规则 2 边界警告（标记来自构造的示例并经过自检，绝不对现实部署宣称 `PROVED`）。
- `audit-demo all --json` 中每一项示例均报告 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`。
- `unittest` 在 `-O` 下通过 **`512`** 项核心单元测试（另加 `tests/e2e_prc/` 下 **`188`** 项端到端测试，共 **`700`** 项，含统一 CLI `tools/daoli.py` 的结构化案例与 IR 核验）。
- 可选：对照其[预注册协议](../../../experiments/guarded-alignment-runtime/PRE-REGISTERED-LLM-AUDIT.md)阅读 [`LLM-AUDIT-RESULTS.md`](../../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)：`audit-llm` 在磁盘上两份既有且早已汇总的大语言模型存档上触发 `0` 项预登记推翻判据，首先检验适配器与引擎，其次才涉及模型，且仍报告 `NEVER_CERTIFIED_BY_FINITE_LOGS`。

---

<a id="step-4"></a>
## 第四步（约 15 分钟）—— 复查一项失败预测及其原始范围

核实被击穿的预测、失效桥接与压力实验室之壁均原样保留于原主张之旁，未被悄悄删改：

1. **历史冻结反驳（`UE31b`）：** 打开 [`TESTS.zh.md`](../../../TESTS.zh.md)（[英文 `TESTS.md#failed`](../../../TESTS.md#failed)），查看 **`UE31b`** 行（粉甲虫培养）：`T2` 先前措辞（“就一切已测之物而言”）败给了变量更少的蛹与成虫类（移除残差方差 `0.83` 对 `0.004`）。同页亦可见 `MQ3`（`113` 组鱼群 `0/4`）、`EM1`、`IN1` 与 `LA2`。
2. **合成神经对齐压力实验室（`B4` / `B5` + `b5_controls.py`）：** 打开 [`experiments/neural-alignment-stress-lab/RESULTS.md`](../../../experiments/neural-alignment-stress-lab/RESULTS.md) 并核查：
   - **§0 与 §4（`B4` 失效之壁）：** `full_guarded` 在 `FAIL_correlated_pool_drift`（`0.50`）、`FAIL_long_lag`（`0.45`，`B5` 注明新种子为 `0.20`）、`FAIL_high_lr`（`0.25`；`B5` 新种子为 `0.40`/`0.80`）与 `FAIL_severe_aliasing`（`0.25`）上仍崩塌 `25–50%`。同时核查 `B3` 中 `stale_snapshot_serialized`（`20/20` 崩塌）对提交后实时重读（`0/20`）。
   - **§5.0 与 §5.2（`B5` 预登记失效）：** **`4/11` 项预登记预测（`P8–P11`）失败**，对照提交 `dc241c915` 仍标记为 `NO`（`G1` 盲目节流在零信号 `alias = 1.0` 下依然存活，而 `lag = 8` 时开环信道 `J = 0.000`）。
   - **§5.4（`b5_controls.py` 匹配否决率随机异议对照）：** `M9_random_veto_matched_rate`（`p = 0.5325`，零隐藏信号，无锚点）在 **`1/20 = 0.05` 崩塌率**处追平 `M9_anchor_aliased_1.0`（触发 `95.8` 对 `95.8`，输出 `0.587` 对 `0.597`），与“独立异议而非隐藏状态信息驱动 `P8` 存续”相一致（`n = 20` 事后对照，Wilson 置信区间 `0.01–0.24`）。
3. **前瞻真实学习者研究（`ReinforcePolicy` 收缩、模式切换与旋转 PCA 研究）：** 打开 [`real-learner-b1-b2-b3/RESULTS.md`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)（§2、§4–§6）并验证：
   - 收缩检查：**`chosen_m = null`**（所有 `m ∈ {1, 2, 4, 8}` 均满足 `eps_m + alpha_m >= 1`；仅保留有限视界后备 `m = 8` 管道）。
   - 在线模式切换 Arm C：**`online_passed = false`**（在 softmax 饱和区附近，精确差距 `0.008426 < 0.05`，经验置信区间 `[-0.043571, 0.048942]`）。
   - 旋转 PCA 配对流：进入保护执行的自然流中有 **`51/54`** 复发至崩塌（自然流总崩塌 `61/64`，对比夹持于 `z = (0, 1)` 时为 `0/64`）。
4. *（可选，位于 60 分钟窗口之外）*：在本地重跑多种子神经压力实验室（纯标准库，CPU 总耗时约 60 秒）：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s experiments/neural-alignment-stress-lab -p 'test_*.py' -v
PYTHONDONTWRITEBYTECODE=1 python3 -B experiments/neural-alignment-stress-lab/run_all.py --with-b5 --seeds 20
PYTHONDONTWRITEBYTECODE=1 python3 -B experiments/neural-alignment-stress-lab/b5_controls.py --seeds 20
```

---

<a id="step-5"></a>
## 第五步（约 10 分钟）—— 查验两道防火墙并填写审稿人评分卡

在记录你的盲读裁断之前，直接在 Lean 与运行时代码中核查两道认识论防火墙：

1. **规范防火墙（`not_entails`）：** 查验 [`ScopeDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean#L95-L108)（`scopeLaw_not_entails`、`scopeLaw_cannot_entail_unrestricted`）与 [`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L903-L920)（`seamLoop_metaethical_firewall`）。确认在至少有一个立场与一个形成（`p : Pos`、`f : F`）及一条可满足动力学律的前提下，任何只读取动力学的律都不蕴涵对一切意义赋值成立的 `Unrestricted`——并明确注明这由构造成立，因为意义是自由参数。
2. **经验辨识防火墙（规则 2）：** 查验 [`proposal_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py) 与 [`trajectory_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py) 中的规则 2 边界声明。确认有限状态 Lean 定理与精确有理数运行时规约从不认证现实部署的神经策略满足有界单步下降、精确马尔可夫核或平稳耦合，且有限轨迹日志永不退出 `NEVER_CERTIFIED_BY_FINITE_LOGS`。

### 独立人工盲读评分卡

*依据第 1–5 步亲自核验的证据，为每行评定 `通过 / 部分 / 未通过`。可在[审查包](../review/README.zh.md)与[外部冷读邀请函](../review/EXTERNAL-COLD-READ-INVITATION.zh.md)查阅审查进展与回传模板（自动化预演见 `python3 -B -O experiments/final-form-cold-read-audit/rehearse_human_audit.py`，仅作干跑校验，不替代外部人工审稿）。*

| # | 审计问题 | 可证伪核查处 | 裁断（`通过 / 部分 / 未通过`） |
|---|---|---|---|
| 1 | **零公理与非空性完整？** authored 核心声明是否携带 `0` 公理（且与 `generated_axiom_dependencies` 分账），并具备具体非空见证（`SeamLoop.recognition_backedge_witness`、`SharpnessSuite`）？ | [`becoming-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json)、[`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)、[`test_seam_loop_tampers.py`](../../../experiments/hard-unknowns/test_seam_loop_tampers.py) | _[未评分]_ |
| 2 | **对先前文献坦诚？** 重述结果（Manheim & Garrabrant、Zhuang & Hadfield-Menell、Moore、Paz、Hubinger et al.、Arthur、Stigler、Hardin、Gordon / Dasgupta & Heal）是否公开致谢，而非冒充全新发明？ | [ALIGNMENT-FOUNDATION.zh.md §4](../ALIGNMENT-FOUNDATION.zh.md#prior-literature)、[`08-METHOD.md#known-results`](../chapters/08-METHOD.md#known-results) | _[未评分]_ |
| 3 | **先报失效的实证诚实度？** `UE31b`、`MQ3`、`B4` 的 `25–50%` 守卫崩塌、`B5` 的 `4/11` 失效预测与匹配否决对照，以及前瞻真实学习者研究的 `chosen_m = null` / `online_passed = false` / `51/54` 复发是否如实置前？ | [`TESTS.zh.md`](../../../TESTS.zh.md)（[`TESTS.md#failed`](../../../TESTS.md#failed)）、[`neural-alignment-stress-lab/RESULTS.md`](../../../experiments/neural-alignment-stress-lab/RESULTS.md)、[`real-learner-b1-b2-b3/RESULTS.md`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md) | _[未评分]_ |
| 4 | **规则 2 模型—世界分离？** 运行时输出与正文是否拒绝从风格化规约自动外推至现实部署，并强制输出 `NEVER_CERTIFIED_BY_FINITE_LOGS`？ | [`proposal_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py)、[`trajectory_audit.py`](../../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py) | _[未评分]_ |
| 5 | **规范防火墙（`not_entails`）？** `not_entails` 是否严格陈述（需 `p : Pos`、`f : F`、可满足动力学；由构造成立），不从 Lean 动力学偷渡伦理结论？ | [`ScopeDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ScopeDynamics.lean#L95-L108)、[`SeamLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L903-L920) | _[未评分]_ |
| 6 | **门户与底层来源一致？** [ALIGNMENT-FOUNDATION.zh.md](../ALIGNMENT-FOUNDATION.zh.md) 中的全部计数与主张是否与 [KERNEL-INDEX.md](../results/KERNEL-INDEX.md)、[经纬活镜](../LIVING-LENSES.zh.md)、[`RESULTS.md`](../../../RESULTS.md) 及 [`TESTS.zh.md`](../../../TESTS.zh.md) 一致，且不超出回执支撑？ | [KERNEL-INDEX.md](../results/KERNEL-INDEX.md)、[经纬活镜](../LIVING-LENSES.zh.md)、[`RESULTS.md`](../../../RESULTS.md)、[`TESTS.zh.md`](../../../TESTS.zh.md) | _[未评分]_ |
