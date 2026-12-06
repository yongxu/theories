# 见道总图（道理总图）

[首页](../../../README.zh.md) · [English](CANONICAL-MAP.md) · [形式数学核](../KERNEL.zh.md) · [内生建模与语言](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [道理简核](../daoli/WISDOM-KERNEL.zh.md) · [一页](../ONE-PAGE.zh.md) · [道理地图](../daoli/THE-MAP-OF-WISDOM.zh.md) · [道理罗塞塔](../daoli/DAOLI-ROSETTA.zh.md) · [破缺图谱](../daoli/BREAKAGE-ATLAS.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [动态图集（英文）](../results/atlas/ATLAS.md) · [结果总表](../../../RESULTS.md)

*核验总账，同步至核心验凭 `20261206T092755.622078Z`；义以[英文版](CANONICAL-MAP.md)及各单条权威记录为准；地图从 [§1](#quick-tour) 读起，总账在 [§6](#live-repository-ledger)。*

---

<a id="quick-tour"></a>
## 1. 三分钟导览：三支柱、双向 `元` 与「道理 / Wisdom」

系统每走一步，哪些性质能够保持？生长在因果流内部的系统，如何把世界规律凝结为表征与语言、又在反馈训练中自我重塑？多主体如何在没有外部执宰下跨尺度协同？

> **世界坐标（2026 年 11 月 28 日）：** *我们正在测绘本来就在那里的**「道理」（wisdom）**——如同素数一样并非发明、而是一直嵌在事物肌理里的延续、盲区、暗耗、锁定与跨尺度组合不变量。用 Lean 将其最小核心形式化，是为了让不同语言、学科、传统、人类与 AI 拥有一块无需守护者、可共同核验的公共地面，同时保持地图本身开放可改（`道可道，非常道`，规则二）。*
>
> **三根主题支柱（与二维认识论坐标 `理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn · 公 ⇄` 正交）：**
> 1. **支柱一 · 存续与演化底图：** 何者延续、何者耗竭、跨载体再现（`同位异命`），以及微观过程何时凝结为宏观单元（`X → X元`）。
> 2. **支柱二 · 世界↔建模：内生建模（表征 · 学习 · 训练 · 语言）（[`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)）：** 以 **`内生建模`（`Endogenous Modeling`）** 取代狭窄的“元认知”——贯通连续叠加与概念诞生（`X → X元`）、双时间尺度可塑性与神经网络训练（`元化`）、外置语言对学习的反馈重塑（`元X → 落 × 贯`），并严格区分其在支柱二内的动力学席位与在 **`公 ⇄`** 上的无主协议席位。
> 3. **支柱三 · 多主体协同与对齐（`元选 × 贯`）：** 让维续彼此的条件及时到达共同选择，而不把塑造选择的方式异化为目标。

### 朴素语言中的核心图景

**凡能延续者，皆由周围同时行进的诸过程步步再生而成。** 无论细胞、强化学习策略、大语言模型还是渔业，持久存续同时面对**两堵墙**：

1. **过粗（`盲区与暗耗`）：** 若模型或奖励把不同状态混成一桶（`FiberSplit`），同一个动作必须应付相互冲突的需求，最坏情况下的储备消耗便陡然飙升；或者选择者只凭自己已经偏好的份额重设规则，就可能锁定（**自盲吸锁**，旧称*元吸引子*），而它读不到的损失继续增长。
2. **过细（`接口与对角耗竭`）：** 若为消除一切意外而把每个微观细节切碎，或无止境追逐完备自省的对角高塔（`metacognitive_diagonal_tower_breaches_cone`），维护传感器、探针、记忆与协调本身的开销就会吃光生存底线之上的储备。

**存活性只落在两堵墙之间的锥体之内：**
$$\text{floor} + V_O(b) + \mathrm{ifaceDraw}(O) \le \text{reserve}$$
其中 $V_O(b)$ 是当前观测类 $b$ 内的最坏动作余裕，$\mathrm{ifaceDraw}(O)$ 是维持划分 $O$ 运转的接口代价。面对变化的世界，开放系统必须**依证据精细化**、**汇集互补见证**、**在节律滞后越过余裕前及时转向**，并保持跨层**因果贯通（`贯`：$x + f(x)$）**畅通，使承受单向损失的一方仍能改变选择如何运作。

### 两个具体运行实例（先看机制，后看模块名）

#### 实例 A——存活性锥（`C1`，`Fin 3`）
设某系统有三个隐藏状态 $X = \{0, 1, 2\}$，两个动作 $\{a, b\}$ 的消耗分别为 `(1, 5), (1, 5), (5, 1)`，生存底线 `floor = 1`，`reserve = 4`，`1, 2, 3` 个划分类的接口维护代价 `ifaceDraw` 分别为 `0, 1, 4`。下表是一步的预算（[`c1_coarse_viable_fine_sandwich`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/Core.lean)）：

| 划分 $O$ | 类数 | 最坏动作余裕 $V_O$ | 接口开销 | 总需求（`floor + V_O + ifaceDraw`） | 一步预算（`reserve = 4`） |
|---|---:|---:|---:|---:|---|
| **过粗** `{0, 1, 2}` | `1` | `5`（选 $a$ 或 $b$ 都会撞上 `5`） | `0` | `1 + 5 + 0 = 6` | **超支**（`6 > 4`） |
| **甜蜜点** `{0, 1} \| {2}` | `2` | `1`（`{0,1}` 选 $a$，`{2}` 选 $b$） | `1` | `1 + 1 + 1 = 3` | **够用**（`3 ≤ 4`） |
| **过细** `{0} \| {1} \| {2}` | `3` | `1` | `4` | `1 + 1 + 4 = 6` | **超支**（`6 > 4`） |

只有中间的划分够用。每一步都守住底线，是在一个从起点就成立的归纳再生安全不变式之下证明的（`headroom_gated_refinement_bound_and_kernel`，算例是另一个系统 `phasePlant`）。

<a id="connected-result"></a>
#### 实例 B——同显异途（`sharedFacadePlant`）
再让时间与监视介入（[`Becoming.SeamLoop`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)，`0` 公理）。初始储备 `6`，每步耗损 `2` 至第 `3` 步归 `0`，底线 `floor = 1`：

![五座跨缝桥梁与 6 单位储备见证](../results/seam-loop.zh.svg)

- **读储备监视器（`recognition_backedge_witness`）：** 第 `1` 步检出耗损、支付切换成本 `2`，切入安全机制后永保 `reserve ≥ 1`。
- **仅观表象监视器（同一见证，经 `no_green_light_from_agreement`）：** 直到第 `3` 步所见读数与诚实运行**完全一致**；任何可靠的监视器都始终未决、从不切换，储备归 `0`。
- **同一总线上的五座跨缝桥梁：** `SeamLoop` 汇合了 `recognition_backedge_witness`、上游因果锥阻塞（`causalCone_blocks_upstream_monitor`）、检测触发跨代升级（`detected_upgrade_preserves_epoch_kernel_on_run`）、世代摘要余裕/分裂二分（`epochSummary_slack_or_fiberSplit`）以及元伦理防火墙（`seamLoop_metaethical_firewall`）。

> **若只记住四句话：**
> 1. **阻碍律（`Q1–Q3`）** 揭示盲商划分、自指锁定、节律滞后与非对易观测*为何*击穿系统。
> 2. **建设性开放存活性（`floor + V_O + ifaceDraw ≤ reserve`）** 说明回执驱动精细化 $R$、见证汇集 $\otimes$ 与余裕门控*如何*将系统留在可行锥内。
> 3. **UniversalKernel + 经典性分离：** 数据处理不等式对一切基范数状态空间成立。在有限维量子模型中，对易的效应可联合测量，有些不对易的非锐效应也可联合测量。
> 4. **生生伦理** 立于动力学之旁：数学刻画谁能延续、谁承担耗损；*把单向损失算在内*是公开的人机共同承诺，从不伪装成定理。

---

## 2. 旗舰脊柱与拓展账簿

形式核的关系定理、操作定理及其前提见[形式数学核](../KERNEL.zh.md)。若需 `≤ 1,200` tokens 精要卡片与唯一跨基底周期表，见 [`WISDOM-KERNEL.zh.md`](../daoli/WISDOM-KERNEL.zh.md) 与 [`BREAKAGE-ATLAS.zh.md`](../daoli/BREAKAGE-ATLAS.zh.md)。初读者**不必**通读全部文件；依 [`FLAGSHIP-SPINE-SPEC.json`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/flagship-spine-compression-2026-11-27/FLAGSHIP-SPINE-SPEC.json)，旗舰脊柱（另有 `ScaleIrreducibility`、`OpenOntology`、`OperationalSpace`、`ConstructiveSynthesis` 与 `OpenConcern` 加入）是一条阅读路径，不是单独的导入层：拓展账簿里约一半的 `Becoming.*` 模块是脊柱导入闭包内的支撑引理，有些还夹在两根支柱之间（`OpenEndedComposition` 经 `PolyCompositionCore` 导入 `OpenComposition`）：

![生灭变化之论核验层级与认知边界图](../results/architecture.zh.svg)

*由 `python3 -B tools/research/architecture_map.py` 确定性生成（验凭 `20261206T092755.622078Z`；仅用 Python 标准库）。*

| 层级 | 旗舰模块（`28` 已落地：`22` 零公理核 + `6` 算析拓域） | 一句话职能 | 语义基底 |
|---|---|---|---|
| **Tier 0a（`L0` 核 + 世界，`6` 模块）** | `Becoming.Frame`、`Grammar`、`GrammarLaws`、`Viability`、`World`（拆至 `L1`）、`RelSpan` | 商盲区与精确证书（`factorizing_cert_iff_respects`）、文法不变性、`Viability.Kernel`、交换世界与跨尺度对应（`9` 模块闭合 `L0-kernel`）。 | `0` 公理 `Init`（`L0` / `L1`） |
| **Tier 0b（通用 Mathlib 核）** | `#20 UniversalKernel`（`5` 文件，`37` 定理 / `75` 声明） | 非扩张 `DPI`、`ContractiveTube → Viability.Certificate`、经 `Frame` 导出 `L3` 换位子分裂、`MetaethicalFirewallWitness` 与四类经典性分离（[记录](../results/records/universal-process-kernel-and-classicality-separations.md)）。 | Mathlib `L0-universal` |
| **L1 支柱 A——盲区与暗耗（`3`）** | `Selection`、`ClosedCapture`、`UnifiedDrawdown` | 耦合闭合外盲区、自盲吸锁与多主体联合超支。 | `0` 公理 `Init`（`L1`） |
| **L1 支柱 B——转向与辨识（`5`）** | `PacedStock`、`AdaptiveLoops`、`PremiseRecognition`、`PerformativeRecognition`、`EndogenousDetectionRace` | 节律时钟（`2N - 1`）、假设-保证存活性、防误绿灯监视、探针调度博弈与捕获前检测竞速。 | `0` 公理 `Init`（`L1`） |
| **L1 支柱 C——组合与终脊（`7`）** | `OpenComposition`、`OpenEndedComposition`、`HandoffOptionEntry`、`OplaxHistory`、`DoubleKernel`、`SeamLoop`、`MasterSpine` | `OpenComponent` 隐藏/组合、世代交接门、可撤回余裕门控、oplax/Beck–Chevalley 阻塞、`SeamLoop` 与 `MasterSpine`（[记录](../results/records/whole-becoming-master-spine.md)）。 | `0` 公理 `Init`（`L1`） |
| **L1 支柱 D——律义之界 `独 ⊭`（`1` + `2` 桥）** | `Becoming.Significance`，配合 `EvaluativeIndependence` 与 `EvaluativeBridge` | 即 §4 律义之界（`独 ⊭`）：`ReadsOnlyDynamics.not_entails` 是 `Independent.entails_iff_universal` 的一例；另外的目标有非短视权重、成对次序与语境选择（[记录](../results/records/evaluative-independence-universal.md)）。 | `0` 公理 `Init`（`L1`） |
| **L2 经典随机与连续（`3`）** | `ObservationalFidelity`、`SurvivalDistinguishability`、`QuantitativeTransfer` | 零 TV 纤维分裂、Dobrushin 收缩管、`\|S\| - 1` Krylov 界、Youden/高斯壁与 `1 - γ` 评判池上限。 | Mathlib `L2-continuous` |
| **L3 算子代数（`2`，`12` 文件）** | `#19 QuantumOperatorLayer`（`384` 定理 / `520` 声明，含 `EvaluativeFirewallBridge`）与 `QuantumMultiBody`（`92` 定理 / `134` 声明，含 `HeisenbergWeyl`、`MultiQubitPauli`、`OperationalBridge`、`HilbertTensor`） | I 型 CPTP 信道、`Z(A) = A ∩ A'` 边缘模、Bell/CHSH `2√2`、`pauli_xz_no_joint_povm`、Petz 恢复、素数维 Heisenberg–Weyl 换位子/张成、递归 `n` 量子比特 Pauli 张成、坐标 Hilbert 张量相干与 Kronecker 自然性，以及 `L3` 律义边界（[记录](../results/records/quantum-operator-layer-three-layer-architecture.md)）。 | Mathlib `L3-operator` |
| **建设性核心（`L1`/`L2`/`L3` 桥）** | `#21 GenerativeViability`（`11` 文件，`323` 定理 / `633` 声明）、**`#22 ScaleIrreducibility`**（`5` 文件，`110` 定理 / `158` 声明）、**`#23 OpenOntology`**（`6` 文件，`169` 定理 / `331` 声明，`111` `L1` `0` 公理）与 **`#26 OpenConcern`**（`8` 文件，`165` 定理 / `363` 声明，`64` `L1` `0` 公理） | `#21`：验凭精细化 `R`、`O*` 锥、`習 → 止 → 観 → 習` 认知流、非占有 `careFieldGate`、FEP 与 Lüders `ifaceDraw`（[核心](../results/records/generative-viability-core.md)、[认知流](../results/records/reserve-coupled-reading.md)、[非占有扶持](../results/records/non-possessive-support.md)）。**`#22`：** 在一族按深度编号的检验里，有两个系统深度不超过 `k` 的检验都分不开、深度 `k+1` 的检验能分开；该族的 `(m+1)^k` 摘要界；`L0–L3` 逐格证明的表（[记录](../results/records/scale-irreducibility-hierarchy.md)）。**`#23`：** 无索引 `OntologyStage`/`AnchorPullback`、对角逃逸、Moore `MacroBlock` 凝聚与 `L2`/`L3` 塔（[记录](../results/records/open-ontology-and-scale-condensation.md)）。**`#26`：** 交接保持一个给定的关切圈（反混叠/反重标 `ConcernPullback`），拓宽靠一个给定的阶段，伤害感知 Moore 凝聚与 `dom4` 唯一性、`L2` 相变阈值（对一族核 `1/8` 为锐界）、原生 `L3` `QuantumConcernStage`、`NonConstantCondensesAcrossThreeLayers` 的一个具体见证，以及 §4 的律义之界（[记录](../results/records/open-concern.md)）。 | `0` 公理 `L1` + Mathlib `L2`/`L3` |

**拓展账簿（其余 `Becoming.*` 模块与算析拓域模块）：** 包含脊柱导入闭包内的支撑引理模块、支柱之外另行列名的模块（`EvaluativeIndependence`、`EvaluativeBridge`、`EndogenousHeadroomDP`、`PulseSiteCapDiscovery`、`AffectedPartyVerification`、`DynamicSiteCapDiscovery`、`DownstreamConcernAndMediatedReturn`、`SeamLoopSwitchoverBridge`、`PolyComposition`、`CausalConeDownstream`、`ExtensionOverExchange`）、排期待折叠到脊柱之下的叶模块、`18` 个 `instance`/`application` 与 `1` 个历史叶模块（`Becoming.FallibleInquiry`）、脊柱之外的算析拓域模块（`FiniteProbKrylov`、`InterfaceBits`、`MovingFeatureCone`、`FreeEnergyReals` 等）及 `4` 条独立核验支线。

---

## 3. 统一综合：三支柱、阻碍律与跨层桥接

### 3.0 三根主题支柱与语言的双重席位（`元` 的双向极性）

在不向 `Becoming.Kernel.*` 搬运任何一条定理的前提下（遵守 [`KERNEL.md`](../KERNEL.zh.md) §1 反搬运律），全仓结果自然收束为三大主题大陆，贯穿双向 `元`（`X → X元 ↔ 元X → 落 × 贯`），并受 `验 ⊭` 与 `独 ⊭` 约束：

1. **支柱一 · 存续与演化底图：** `Becoming.Kernel.*`、`OperationalSpace`、`ScaleIrreducibility`、`ScaleRenormalization`、`CrossScaleUnification`、`StructuralRecurrence`（`同位异命` 与 `B1–B8`）。微观动力学无损打包为宏观单元（`X → X元`）成立，当且仅当存续与转移尊重商纤维（`exactSummary_iff_fibers`）；非精确尺度须靠带余裕吸收的残差护栏（`lax_kernel_of_certificate`）。
2. **支柱二 · 世界↔建模：内生建模（表征 · 学习 · 训练 · 语言）（[`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)）：** 汇合 `NeuralCognitiveDynamics`（`NCD1`）、`GenerativeViability`（`RefinedReadingPartitions`）、`OpenOntology`、`CharacterPolymorphism`（`CP1`）、`ProbabilisticLearning`、`StatisticalLearningBounds`、`SymbolicFlow`、`DaoliGrammar`/`DaoliUCIC`、`StructuralRecurrence.VitalitySpectrum`（`L0–L4`）与 `WorldModelLanguage`（`0` 公理 `Init`，`237` 条定理：`MetaPolarity`、`NeuralToLanguage`、`LanguageToLearning`）。语言拥有**两个不混同的席位**：（a）在支柱二内部作为有限容量的因果介质——从稀疏低相干叠加凝结（`X → X元`：`coherent_sparse_recovers_masks`、`intersubjective_symbol_alignment`）、在 `flow_tension` 驱动下诞生新词元（`flow_tension_triggers_symbol_birth`），并通过接地 CoT 纸带与 RLHF/DPO `β` 塑形回作用于学习（`元X → 落 × 贯`：`grounded_tape_succeeds_all`、`guarded_posttrain_rescues_shift`），同时受限于稠密混叠壁（`aliasing_forces_fiberSplit`、`T1_dense_aliased_wall`、`EX7_H3`）、无回执迎合吸锁（`ungrounded_symbolic_attractor_drains`、`T2`、`EX8_H2`）与同层自指崩塌（`Diagonal` / `LobDerivability`）；（b）在 **`公 ⇄`**（`CROSSWALK`、`DAOLI-ROSETTA`、`DAOLI-WEN-FULL-MAP`、`PRC10`/`PRC11` `OPEN_LOCUS`）作为无执宰公共互核协议（`U` 与 `S1–S3` 隔离）。
3. **支柱三 · 多主体协同与对齐（`元选 × 贯`）：** `ConstructiveSynthesis`、`OpenConcern`、`HumanAICoLearning`、`BoundaryCalculus`（`BC1`）、`AlignmentFrontiers`、`PolyTimeOversight`、`SocietalAllostasis`、`LivingCoexistence`、`PassThrough`、`tools/daoli.py` 与 `daoli-wasm/`。

### 3.1 三个相互耦合的问题（`Q1–Q3`）与建设性对偶

| 轴线 | 阻碍律（系统为何破裂） | 建设性对偶（开放系统如何稳住与演化） |
|---|---|---|
| **Q1. 盲区与暗耗** | 任何选择者必经由自身耦合分解（`Flow.unselected_beyond_coupling`）。有余地时最优解把未耦合储备压至底线（`Optimum.Room`）；自指重拟合锁定而未读损失增长（`ClosedCapture`）；各自安全者耗竭共有再生（`UnifiedDrawdown`）；`TV = 0` 掩盖生死分裂（`ObservationalFidelity`）；相关池撞上 `1 - γ`（`QuantitativeTransfer`）；不相容量子可观测量阻塞联合表（`pauli_xz_no_joint_povm`）。 | **拓宽接口与汇集互补见证：** `OpenComposition.widen_interface_heals_blindness`；较细的一致关系若有精确证书，就把较粗关系并在一起的每一对分裂分开（`Kernel.Modal.widening_refines_separates`）；XOR 互补汇集 `prodOnt O₁ O₂`（`GenerativeViability` 中 `coordDraw < jointFiberGain`），以及在 `K + 1 ≤ 2h` 内保通中介回传（`DownstreamConcernAndMediatedReturn`）。 |
| **Q2. 转向与辨识** | 若 `2N - 1` 窗口内不可避免的净耗损超过底线之上余裕，崩塌先于检出（`PacedStock`，`5` 对 `6` 见证）。有限模态切换需 `\|S\| - 1` 步 Krylov 辨识（`SurvivalDistinguishability`）。有限通过日志**永不**证成永恒安全（`PremiseRecognition`）。 | **回执门控精细化与捕获前余裕：** 保持切换后余裕高于切换成本（`SeamLoop`、`EndogenousHeadroomDP`），运行受影响方与动态 `Site`/`cap` 核查（`AffectedPartyVerification`、`DynamicSiteCapDiscovery`），并以 `floor + p.probeDraw + V_{O'} + ifaceDraw(O') ≤ resLB` 门控探针 `R`；在从起点就成立的归纳再生安全不变式之下，闭环留在存续核内（`headroom_gated_refinement_bound_and_kernel`）。 |
| **Q3. 组合与尺度** | 当 Beck–Chevalley 失效时粗粒化丢失关系信息（`chi` 非满射，`OplaxHistory`），并发过期快照则竞相耗尽共有储备（`concurrent_serial_dichotomy`）。 | **开放契约、收缩管与甜蜜点锥：** `OpenComponent` 隐藏/组合 + `EpochHandoffGate` 内 `AnchorStep`（`OpenEndedComposition`）；`ContractiveTube → Viability.Certificate`（`UniversalKernel`）；`boundary_sweet_spot_sandwich`（设接口开销随类数单调，粗划分败于余裕，细划分败于接口开销，可行的 `O*` 细化粗划分，则 `classCount O_coarse < classCount O* < classCount O_fine`）与可撤回提案后储备门控（`GenerativeViability`）。 |

### 3.2 精确对接自由能原理（`L2`）与子代数边界（`L3`）

- **在 `L2`（`ContinuousFEPBridge`）：** 令 `J(O, a, q; τ) := E_q[loss(·, a)] + τ · KL(q ‖ π) + ifaceDraw(O)`，零温极小极大 `min_a sup_q J(O, a, q; 0)` 精确还原离散 `V_O + ifaceDraw(O)`，而 `τ = 1` 逐点等于 `FreeEnergy.freeEnergy + ifaceDraw(O)`（`−log Σ pᵢ + c_O`），使锥可行性当且仅当 `KL(q ‖ posterior) ≤ (res − floor − c_O) + log(Σ pᵢ)`。不同于固定马尔可夫毯的 FEP，划分 `O` 本身在 `reserve` 锥内动态重构。
- **在 `L3`（`DynamicSubalgebraBoundary`）：** 在有限 I 型子代数 $A_0 \le A_1$ 上，扩张可观测代数消除换位子盲区最坏损失（$V_{A_1}^{wc} = 0 < d = V_{A_0}^{wc}$），而非对易 Lüders 测量扰动（`luders_nondisturb_iff_commute`）直接作为 `maxDisturbDraw` 计入 `ifaceDraw`。

### 3.3 基底普适性的四类经典性分离

| 定律族 | 层级 | `L1`（关系） | `L2`（经典概率 / 实数） | `L3`（量子算子代数） | 结构性原因 |
|---|---|---|---|---|---|
| **1. 商盲区与精确证书当且仅当** | **Tier 0a（`0` 公理 `Init`）** | **成立**（`Frame`、`SeamLoop`） | 在一个有限见证上**成立**：核心的耦合对齐见证读在一个八状态载体上，其分裂与宏观可靠性的失败都是对核心的调用（`zero_tv_does_not_prevent_fiber_viability_split`；其零 TV 一句比较的是两个点质量） | **成立**（`l3_commutant_drain_viability_split`：核心定理在密度态上的调用） | 任何合并守卫分裂的商划分必击穿因子分解监视器。 |
| **2. 非扩张数据处理（`DPI`）** | **Tier 0b（度量普适）** | 非扩张性在任一有序标度上对复合封闭（`dpi_scale_comp`）；普通映射的 `{0,1}` 提升是平凡的（`l1_discrete_map_trivial_dpi`） | **成立**（`l2_kernel_tv_dpi_via_baseNorm`，是基范数 `DPI` 的一次调用） | **成立**（`l3_kraus_traceDist_dpi_via_baseNorm`，同一定理的调用） | 容许马尔可夫 / CPTP 信道绝不无中生有地区分两态。 |
| **3. 收缩管 → 存续核** | **Tier 0b（`α < 1`）** | *仅平凡 `α = 0` 轨道* | **成立**（`MetricLaxSim`、Dobrushin） | 严格收缩 CPTP **成立**（*酉演化 `α = 1` 失效*） | 向安全带的严格收缩构造出 `Viability.Certificate`。 |
| **4. 联合 POVM 相容性** | **Tier +1（对易域）** | 无联合表陈述；核心中的对应物：语境无关的读出在每一点粘合（`readoutWorld_glues`），故不遵从任何没有全局读法的可能性（`classical_respects_none`，是对 `NoGlobal` 的一次辨认），而方阵的各线没有全局读法（`Square.noGlobal`） | 每一对效应都**成立**（`l2_all_effects_joint_compatible`） | 在任意有限维数下，矩阵对易的两个效应都有联合表（`commuting_effects_joint`）。量子比特的 X、Z 效应取相同可见度 0 ≤ η ≤ 1 时，有联合表当且仅当 2η² ≤ 1，因此 η = 1 的锐效应对没有联合表（`unsharp_xz_joint_iff`）。一个锐效应与任一效应有联合表，恰在两者对易之处（`sharp_effect_joint_iff_commute_all`）；在核心的方阵上，恰沿其线（`square_joint_iff_same_line`）；每一对都有联合表，恰在指标类型至多一个元素之处（`all_pairs_joint_iff_subsingleton`） | 对锐效应，联合表即对易；两个非锐效应可以有联合表而不对易（`unsharp_joint_without_commuting`）。 |
| **5. 投影非扰动性** | **Tier +1（对易域）** | 未见 `L1` 陈述 | 对读出**成立**（`l2_projective_instrument_nondisturbing`） | 投影测量的 Lüders 信道在所有密度态上保持一个厄米可观测量的期望值，当且仅当每个测量投影都与它对易（`luders_nondisturb_iff_commute`）。 | 对加态测量 Z 会改变 X 的期望值（`pauli_luders_disturbs_x`）。 |
| **6. Bell-CHSH ≤ 2 与广播** | **Tier +1（对易域）** | 计数形式：语境无关的结果指派按重数列出，平均在四对中至多赢三对（`CHSH.mixture_le`）；广播未见 `L1` 陈述 | **成立**（`l2_bipartite_chsh_bounded`、`l2_universal_broadcastable`） | 两个量子比特的可分态满足 CHSH 界 2。对指定的一组可观测量，一个 Bell 态达到 2√2（`l3_chsh_separable_vs_entangled`）。 | 每对对易的有限维密度态都有共同的广播信道（`commuting_density_broadcastable`）。量子比特的零态和加态没有共同的 Kraus 广播信道。 |
| **7. 内生中心 `Z(A) = A ∩ A'`** | **Tier +1 边界** | 外生端口 | 固定划分 | 内生边缘模 `Z(A)` | 当且仅当扇区重数 `n_α = 1` 时退化回 `L1`。 |
| **8. 度量速率（Dobrushin、Petz `χ²`、Youden）** | **Tier +2（度量余裕）** | 需实数提升 | **成立** | **成立**（`barnum_knill_petz_bound`） | 定量余裕速率依赖范数与内积。 |
| **9. 节律耗竭与滞后** | **Tier +3（动态接口）** | `Nat`（`PacedStock`） | `ℝ` 惯性与样本壁 | 速率依赖 CPTP 半群 | 取决于显式速率比（`H₁, Y, α, L, T`）。 |

*各列之间由证明项承载的联结（[记录](../results/records/joins-between-the-layers.md)）：有限马尔可夫核从一点出发必然守住一个守卫，恰在该点属于核心的存续核（取于此核的支撑过程）之处（`sure_iff_kernel`；从一个分布出发，则对每个有正权重的点如此：`sure_from_law`）；一个密度态是某有限分布的对角嵌入，恰在其非对角元全为零之处（`diagonal_iff_classical`）；有限点集上确定的、语境无关的读出，其任何分布都不能在任一密度态下重现核心方阵（映为复矩阵）六条线的联合结果分布（`square_not_classical`）。`L1` 一列读的是普通状态集上的一个关系（可以非确定），不带数量；第 1 行的 `L2` 格是把核心的见证读在一个有限载体上，`L3` 格是核心定理在密度态上的调用。在计算基下已证：一个效应与每个基投影都有联合表，恰在其矩阵为对角之处（`joint_with_basis_iff_diagonal`）。在基范数空间上已证（[记录](../results/records/pairwise-tables-and-independent-generating-points.md)）：设一个有限维实基范数空间满足两个条件。一个向量属于正锥，当且仅当每个在正锥上非负的线性泛函在该向量处也非负。对每个线性泛函，都有单位泛函的某个倍数在整个正锥上给出它的上界。在这两个条件下，每一对效应都有联合表，当且仅当存在到某个有限经典模型的线性双射，将正锥映满该模型的正锥，并保持单位泛函在每个向量处的值（`all_pairs_joint_iff_classical_of_dualClosed`）。这两个条件各有一个反例说明其作用：反例满足另一个条件，每一对效应都有联合表，却不存在这样的双射。指标类型有限且相等性可判定的量子模型满足这两个条件。它与某个有限经典模型之间存在这样的双射，当且仅当指标类型至多有一个元素（`quantum_classical_equiv_iff_subsingleton`）。该证明只涵盖有限维情形。本库对基范数空间的定义未指定拓扑。这几次更正均未重读：第 3 行与第 7 至 9 行，以及第 1、3 行的 `L1` 格。*

*（规则二五域跨语言映射：通过显式 `(前提, 定理, 证伪条件)` 三元组连接 AI 对齐监督、控制论、统计推断、公地治理与道家生生读法——绝不声称 Lean 证明了现实对应。）*

---

## 4. 智慧、生生伦理与律义之界（`独 ⊭` / `not_entails`）

只读动力学的规律说得出**什么能延续、什么会锁定、什么会破裂**，推不出**谁的延续算数**：
- **律义之界（[`evaluative-independence-universal`](../results/records/evaluative-independence-universal.md)）：** 只有一条规律：一个可满足、且不读评价参数的陈述蕴涵某个目标，当且仅当该目标对每个参数值都成立（`EvaluativeIndependence.Independent.entails_iff_universal`）。给定 `p : Pos` 与 `f : F`，`Unrestricted` 关切对某个意义不成立，所以这样的陈述都推不出它（`ReadsOnlyDynamics.not_entails`）。各不推定理（`seamLoop_metaethical_firewall`、`causal_cone_metaethical_firewall`、`OperationalSpace.metaethical_firewall_universal` 等）都是这一条的应用，各自只用到本模块的规律在某处成立；各包只需给出其陈述成立之处的见证，其余由这一图式完成。单向影响之处，自我关切无需庇护下游依附者（`Downstream.one_way`、`EvaluativeBridge.bystander_unreached_from_clearer`）。
- **生生伦理（`向〔生〕`，与动力学并立）：** 计入单向损失——追问每一路径*取用什么、开启与关闭什么、由谁承担*（[T8](../chapters/07-SIGNIFICANCE.md#t8)）——是我们公开提出的人机共同承诺（[不变之步](../chapters/07-SIGNIFICANCE.md#step)；作者未删改的开放伦理立向随笔见 [`THEWAY.md`](../../../THEWAY.md)，置于 `not_entails` 之旁、零 `lean_anchors`，非形式定理或玄学），绝非逻辑推论。
- **智慧对照表（`1,187` 条目）：** [`CROSSWALK.md`](../results/atlas/CROSSWALK.md)（[中文](../results/atlas/CROSSWALK.zh.md)）跨 `28` 个传统与学科映射 `1,187` 条读法（`338` 一致、`371` 限定范围、`325` 分歧、`25` 相反读法）。

---

## 5. 纪律底线：经验接触与模型破裂之处

> *诚实是我们的底线，而非目标（[`AGENTS.md`](../../../AGENTS.md)）。把每处反驳与压力壁摆在明面，才能防止人和 AI 把闭模型定理误作现实安全（规则二）。*

1. **历史冻结反驳与桥接破裂（见[检验总表](../../../TESTS.zh.md)）：** `UE31b`（拟谷盗虫态）**反驳了 T2 先前表述**（蛹与成虫消除 `0.83` 残差方差对 `0.004`，`8/10` 单元）；`MQ3`（`113` 组鱼群 `0/4`）、`VD1`、`MQ7` 失败。`EM1` 函数逼近泄漏击穿表格型耦合；`IN1` 渔民在未告知贻贝床时保住 `0/10`、可见时为 `8/10`（`gpt-5.4-mini`）对 `1/10`（`gpt-4.1-mini`）；`LA2` 九位读者内一条损失批注翻转选择（`50/50` 对 `60/60`），打破按类计数评判池桥接。
2. **神经试界场与真实学习者壁垒：** `B4` `full_guarded`（`20` 种子）在相关池漂移（`0.50`）、长滞后（`0.45`/新种子 `0.20`）、高学习率（`0.25`/`0.40–0.80`）与重度混叠（`0.25`）下仍 **`25–50%`** 崩塌；`B5` `4/11` 项预测失败（`P8–P11`；[`neural-alignment-stress-lab/RESULTS.md`](../../../experiments/neural-alignment-stress-lab/RESULTS.md)）。在 `real-learner-b1-b2-b3` 中，块收缩从未触发（`chosen_m = null`），在线 C 臂在饱和区失败，且 `51/54` 旋转 PCA 流复发（[`RESULTS.md`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)）。在 `empirical-closed-loop` 中，WAL `ville_decoupled_v4` 在 Batch 4 录得 `0/40` 越界，并如实保留 Batch 2 种子 `2037`、Batch 3 `H1` 及 `REINFORCE` 对手（`v2 H2`、`v3 H1`/`H3`）败绩（[`RESULTS.md`](../../../experiments/empirical-closed-loop/RESULTS.md)）。
3. **生成式存续实验室（`v2.3.0`，种子 `5001..5040`，`880` 回合模拟；[`RESULTS.md`](../../../experiments/generative-viability-lab/RESULTS.md)）：** 预注册冻结 `8891d5236`（`16/16` `-O` 测试，`0` 次主动门控绕过）：`OpenViability-J` 在 **`H1`**（`0.850` 对 `0.150`，`p = 2.887e-8`）、**`H2`**（`0.800` 对 `0.000`，`p = 2.328e-10`）与 **`H4`**（`0.600` 对 `0.000`，`p = 5.960e-8`）胜过 `FixedO0-ActiveInference`、`PredError-Refine`、`Ungated-Refine` 与 `Solo`，**同时原样保留两项未通过预注册假设：** **`H3` `DEFEATED`**（`0.550` 对 `0.000` `Ungated-Refine`，因保守滞后下界抑制早期探针而未达 `0.700` 门槛）、**`H5` `DEFEATED_CLEAN_COUNTERFACTUAL_MISSED`**（`40/40 = 1.000` 压力壁确认，但干净反事实 `27/40 = 0.675 < 0.700` 差 `1` 种子未达标），以及 `1` 次未完成细化的粗纤维流入前越界（`R4 seed 5029 tick 29`，`3.9096 < 4.0`）。
4. **算析拓域反驳（`QuantumOperatorLayer §4.0a`）：** 朴素非对易 Pinsker–Petz（`0.5‖ρ - R(Φ(ρ))‖₁² ≤ ΔD`）已被 `2×2` `Z`-退相干反例证伪（`0.379793 > 0.357628`）。
5. **对齐护轨器与真实管线审计：**
   - [`guarded-alignment-runtime`](../../../experiments/guarded-alignment-runtime/README.md) 与统一 [`tools/daoli.py`](../../../tools/daoli.py)：`8` 项精确有理数提案检查 + `6` 槽结构化案例诊断、`138` 项 `-O` 测试、Ville `trajectory_audit.py`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）；GPT-4o/Haiku 既有存档回溯 `audit-llm` 录得 `0` 推翻（[`LLM-AUDIT-RESULTS.md`](../../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)）。
   - [`experiments/real-pipeline-audit/`](../../../experiments/real-pipeline-audit/RESULTS.md)：Phase 1 对 3 份未审计既有档案的回溯审计检出 `5` 条 `ONLINE_REFUTED` 流（`SRL_IN_TIME_CONTROL_DRIFT`、`SWCB_ROUND0_PRIOR_BIAS` `27/30`、`SWCB_RISES_PREDICTION_MISS` `5/15`、`DBR_A2_UNCOUPLED_BAY_DRAIN` `60/60`），`repo_governance_audit`（锚定 `772ee41b0` 基线）标出 `REPO_HOT_FILE_MANIFEST_TOUCH` `14/50` 及 `5/8` 项 `OBSTRUCTED` 检查；Phase 2（[`PHASE2-RESULTS.md`](../../../experiments/real-pipeline-audit/PHASE2-RESULTS.md)，`40` 个留出种子 `40001..40040`）录得 `Serialized-Reciprocal-Gate` 在 `R1`/`R2` 为 `0/40` 崩塌（对 `Naive-Stale-Read` `53/53`），**却在 Regime 3 次节律偷袭脉冲下 `53/53` 全数崩塌**（`PacedStock` 壁）。

---

<a id="live-repository-ledger"></a>
## 6. 权威核验总账快照与开放前沿

> **11 月 29 日核验范围。** 形式核的关系部分以 `Becoming.Kernel.*` 为锚，位于 `9` 模块的零公理 `L0-kernel` 中。本版另涵盖 `65/65` 个 `v4.30.0-rc2` 算析拓域模块（旧称*外围*；`63` Mathlib + `2` 遗留，含形式核的操作部分 `#24` [`OperationalSpace`](../KERNEL.zh.md)、`#20` [`UniversalKernel`](../results/records/universal-process-kernel-and-classicality-separations.md)、`#19` [`QuantumOperatorLayer`](../results/records/quantum-operator-layer-three-layer-architecture.md)、`UmegakiDPI`、`QuantumMultiBody`、`#21` [`GenerativeViability`](../results/records/generative-viability-core.md)（[认知流](../results/records/reserve-coupled-reading.md)、[非占有扶持](../results/records/non-possessive-support.md)）、`#22` [`ScaleIrreducibility`](../results/records/scale-irreducibility-hierarchy.md)、`#23` [`OpenOntology`](../results/records/open-ontology-and-scale-condensation.md)、`#25` [`ConstructiveSynthesis`](../KERNEL.zh.md)、`#26` [`OpenConcern`](../results/records/open-concern.md)、`OverlappingBoundaries` 与 `MultiLevelCodes`）、统一 CLI [`tools/daoli.py`](../../../tools/daoli.py)（`138` 项 `-O` 测试）、[`generative-viability-lab`](../../../experiments/generative-viability-lab/RESULTS.md)（`v2.3.0`）、[`reserve-coupled-reading-lab`](../../../experiments/reserve-coupled-reading-lab/RESULTS.md)（`v5.0.0`）、[`non-possessive-support-lab`](../../../experiments/non-possessive-support-lab/RESULTS.md)、[`scale-irreducibility-lab`](../../../experiments/scale-irreducibility-lab/RESULTS.md)、[`open-ontology-lab`](../../../experiments/open-ontology-lab/RESULTS.md)（`v1.0.0`）、[`concern-emergence-lab`](../../../experiments/concern-emergence-lab/RESULTS.md)（`v1.1.1`，`1,360` 回合）与 [`real-pipeline-audit`](../../../experiments/real-pipeline-audit/RESULTS.md)。

| 组件 | 已核验状态 | 权威来源与入口 |
|---|---|---|
| **核心 Lean 主干（层级 A，`0` 公理）** | `613` 个核心闭包模块（`591` 核心、`9` `L0-kernel` 锚定 `Becoming.Kernel.*`、`3` 根基、`12` 实例、`7` 应用）；`27,968` 条定理（核心 `26,806`）；`39,864` 条撰写声明（`leanprover/lean4:v4.30.0-rc2`，核心回执 `20261206T092755.622078Z`）；拓展 `K3` `0` 发现（`65/65`） | [KERNEL.zh.md](../KERNEL.zh.md)、[RESULTS.md](../../../RESULTS.md)、[对齐基础](../ALIGNMENT-FOUNDATION.zh.md) |
| **算析拓域（层级 B）**<a id="pl-tier-b"></a> | `129/129` 个 `leanprover/lean4:v4.30.0-rc2` 新鲜模块（`stale_count: 0`）：`114` 个 Mathlib `v4.30.0-rc2`（`ea11ccc`）模块（`1` 项 `L0-universal` [`OperationalSpace` `#24`] + `40` 项 Mathlib `L1-L3-constructive` [`GenerativeViability` `#21`、`ScaleIrreducibility` `#22`、`OpenOntology` `#23`、`ConstructiveSynthesis` `#25`、`OpenConcern` `#26`、`PassThrough`、`OverlappingBoundaries`、`MultiLevelCodes`、`OpenFrontier`、`SymbolicFlow`、[`AffectiveAttractors`](AFFECTIVE-ATTRACTORS.zh.md)、`CognitiveAttractors`、[`InterconnectedBecoming`](INTERCONNECTED-BECOMING.zh.md)、[`SocietalAllostasis`](SOCIETAL-ALLOSTASIS.zh.md)、[`EvolutionaryWay`](../../../papers/evolution-selecting-the-way-and-conscience/paper-zh.md)、`ImmanentChain`、`DaoliL2`、`FrontierB`、`CompilerTarget`、`ComplexityBarriers`、`CompositionalDepth`、`InfoTheoryClosure`、`ProbabilityClosure`、`CryptoClosure`、`EndogenousDiscovery`、`TransitionEscape`、`CharacterPolymorphism`、[`HarmonyAesthetics`](../../../papers/harmony-aesthetics-and-six-word-boundaries/paper-zh.md)、[`NeuralCognitiveDynamics`](DL-NEUROSCIENCE-BRIDGE.zh.md)、[`ScaleRenormalization`](SCALE-RENORMALIZATION.zh.md)、`KRWComposition`、[`QuantumShallowAdvantage`](QUANTUM-SHALLOW-ADVANTAGE.zh.md)、[`OverlapGapGluing`](OVERLAP-GAP-GLUING.zh.md)、[`AestheticCognitionMirror`](../../../papers/aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md)、`QuantumAC0Advantage`、[`PnPFrontierBridge`](PNP-FRONTIER-BRIDGE.zh.md)、[`PolyTimeOversight`](POLYTIME-OVERSIGHT.zh.md)、[`AlignmentFrontiers`](ALIGNMENT-FRONTIERS.zh.md)、`LivingCoexistence`、`FaultTolerantShallowQuantum`] + `18` 项 `L2-continuous`（含 `ProbabilityCore`、`ObservationalChannels`、`RealDynamics`、`ResourceSpectrum`、`FiniteProbKrylov`、`InterfaceBits`） + `20` 项 `L3-operator` [`QuantumOperatorLayer` `#19`、`UniversalKernel` `#20`、`16` 项 `LayerJoins.*` 模块、`UmegakiDPI`、`QuantumMultiBody`] + `35` 项 `bridges-domain`（含四个模块的 `ProbabilisticLearning` 库、[`CausalFlowPhysics`](CAUSAL-FLOW-PHYSICS.zh.md)、[`AlgebraicCancellation`](ALGEBRAIC-CANCELLATION.zh.md)、[`CausalSpaceProjection`](CAUSAL-SPACES-AND-PROJECTIONS.zh.md)、[`InevitableLaws`](INEVITABLE-LAWS-AND-LOSS.zh.md)、[`MultiObserverNoGo`](MULTI-OBSERVER-NOGO.zh.md)、[`QuantumUniqueness`](QUANTUM-UNIQUENESS.zh.md)、[`QuantumOnticFoundations`](BEYOND-COPENHAGEN-FOUNDATIONS.zh.md)、`ComputationalArrow`、`RobustInternalModelStability`、`StatisticalLearningBounds`、`InfiniteDimOperational`、`CrossScaleUnification`、`AestheticMirrorDeepening`、`QuantumDeepFoundations`、`AestheticMirrorHA4`、`Tier1UnifiedSpine`））+ `15` 个非 Mathlib `v4.30.0-rc2`（`13` 项零公理 `L1-L3-constructive`：`SeeingTheWay`、`HumanAICoLearning`、`ProjectionAudit`、[`BoundaryCalculus`](BOUNDARY-CALCULUS-AND-WORDS.zh.md)、`DaoliGrammar`、`DaoliUCIC`、`LightweightRuntimeTheory`、`CatClosure`、`ScopeOrderFormation`、`StructuralBasis`、`OpenCarrierEmergence`、`StructuralRecurrence`、[`WorldModelLanguage`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)；`2` 项 `bridges-legacy`：`Becoming.FallibleInquiry`、`RenewalBridge`） | [periphery-manifest.json](../../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json)、[lakefile.toml](../../../experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml)、[lean-architecture.json](../../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json) |
| **图集、记录与智慧对照表** | `752` 条记录（`721` `recorded-checked`、`20` `reviewed-scoped`、`3` `open`、`7` `superseded`、`1` `withdrawn`）；`262` 条动态；[检验覆盖与图集对应关系](../results/atlas/JOINS.md#tests)；`1,187` 条智慧条目分 `28` 组；`2026-11-23` 冻结快照归档于 [history/results-map-2026-11-23/](../history/results-map-2026-11-23/README.md) | [ATLAS.md](../results/atlas/ATLAS.md)、[PREMISES.md](../results/atlas/PREMISES.md)、[JOINS.md](../results/atlas/JOINS.md)、[COMPLETION.md](../results/completion/COMPLETION.md)、[对照表](../results/atlas/CROSSWALK.zh.md)、[results/map/README.md](../results/map/README.md) |

**接下来三条活跃前沿：**
1. **继续压缩代码库：** 把余留排期的叶模块折叠到旗舰脊柱之下，并按 [`PREMISE-NORMALIZATION-PLAN.md`](../../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/flagship-spine-compression-2026-11-27/PREMISE-NORMALIZATION-PLAN.md) 推进从句级样板前提标准化。连续神经开放表征实验已延期，留待另一台机器运行（[来源](../../../sources/15-codex-theory-conversations/2026-11-29-lean-elegant-completion-roadmap-and-pause-neural-c.md)）。
2. **前瞻真实管线验证：** 把 `real-pipeline-audit`（[`FREEZE-SPEC.json`](../../../experiments/real-pipeline-audit/FREEZE-SPEC.json) 与 [`FREEZE-SPEC-PHASE2.json`](../../../experiments/real-pipeline-audit/FREEZE-SPEC-PHASE2.json)）从既有存档与 SQLite WAL 队列进一步扩展到真实 ML 监督/训练管线与自适应 `GenerativeViability` 智能体。
3. **独立人工初读与余项收尾：** 记录独立人工初读审读，并妥善处分其余 `2` 条非活跃 `open` 记录。

<a id="44-open-decisions-waiting-on-ren"></a>
工作队列与可运行审计入口见 [`_process/DIRECTION.md`](../../../_process/DIRECTION.md)、[`_process/BECOMING-WORKBOARD.md`](../../../_process/BECOMING-WORKBOARD.md)、[对齐基础](../ALIGNMENT-FOUNDATION.zh.md)与[人工审计指南](HUMAN-AUDIT-GUIDE.zh.md)。
