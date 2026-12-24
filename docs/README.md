# 文档与全景地图 · Docs, Full-Picture Panorama & Papers

> **求真与智慧先行，全景一体**：本项目真正的方向，是**求真**（弄清什么在现实中真正成立、边界在哪里、错觉如何发生）与**在具体处境中看得清、选得对的活智慧**（*生其所未生，而不绝其所由生*）——既不是自造尺子的「过家家」，也不是为了刷表而不断迭代 `LOOP` 的机械循环。*生生之问*贯通基础逻辑、物理量子、生命生态、学习理论、活文与对齐，不驱逐任何领地；当下最紧迫的现实关切是 Alignment，而[**对齐诚实核对账本 (`docs/LOOP.md`)**](LOOP.md)只是一份朴素的工程自检工具（防止论断与证明、实测、工具脱节的仆人，而非研究目的本身），同时严守**反借用声望防火墙**（非对齐领域数学深度绝不冒充对齐证据）。

[**全局一页纸 (`THE-WHOLE-PICTURE.zh.md`)**](THE-WHOLE-PICTURE.zh.md) · [**English (`THE-WHOLE-PICTURE.md`)**](THE-WHOLE-PICTURE.md) · [**对齐闭环总账 (`LOOP.md`)**](LOOP.md) · [**形式数学核 (`KERNEL.zh.md`)**](KERNEL.zh.md) · [**形式化导览 (`formal/README.md`)**](../formal/README.md) · [**自动模块总表 (`formal/INDEX.md`)**](../formal/INDEX.md) · [**实证与败绩总簿 (`TESTS.zh.md`)**](../empirical/TESTS.zh.md) · [**设计档案 (`design/README.md`)**](design/README.md) · [**历史组件与图谱 (`history/README.md`)**](../history/README.md) · [**English Front Door (`README.md`)**](../README.md)

---

## 全景八行地图 · 8-Row Question-Based Full-Picture Panorama

每一行按**根本原问**（而非静态学科仓）组织。第一张表说明每一行的**范围与证据地位**，并区分它对 Alignment 原问的关系（`Evidential` 直接证据 vs. `Horizon` 开放视域）；第二张表给出每一行的**原问 · 目前守得住的最强回答 · 仍然存活的对手解释 · 什么观察会让我们改口**。两张表都直连已解包的只读历史组件（[`history/pieces/`](../history/pieces/MANIFEST.json)）与分支快照（[`history/branches/`](../history/branches/README.md)）。

**证据地位图例：** **现役核验**＝`main` 上由门禁重建的代码或证明；**归档数学（明示前提）**＝切仓前已机检、但不在 `main` 重建的数学，只在写明的前提下成立；**外部接触**＝与真实模型、数据或硬件的预注册接触，败绩一并保留；**开放笔记**＝尚未核验的工作稿与探路分支。一行的数学深度不替另一行作证；非对齐领域的深度不算对齐证据。

| # | 原问与领地 · Question & Territory | 现役主干锚点 · Live Anchors | 范围与证据地位 · Scope & Evidence Standing | 对齐关系 · Alignment Relation | 历史组件与其他入口 · History & Other Entrances |
|---:|---|---|---|---|---|
| 1 | **生成与关系根基** · 只从差异、变化与关系出发，什么构成不可再约的生成核？ | [`OneOperator.lean`](../formal/Dao/Core/Kernel/OneOperator.lean)（同一条算子，从一个单元说起）· [`formal/README.md`](../formal/README.md) · [`KERNEL.zh.md`](KERNEL.zh.md#ch4-one-operator) | **现役核验**：`Dao.Core` 零公理、仅 `Init`（零 `.injEq` 豁免）。**归档数学（明示前提）**：`Becoming/Kernel` 与 [`RelationalNecessity.lean`](../history/pieces/alignment-and-governance/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L49-L81)（五条前提各推出相应结构；四柱是定理索引，不是普遍必然）。无外部接触。 | `Evidential`（`FiniteLog`、`Boundaries` 两道边界）+ `Horizon` | [`foundations-and-logic/PIECE.md`](../history/pieces/foundations-and-logic/PIECE.md)（`Becoming/Kernel`、2022 种子稿、[`LINEAGE.zh.md`](../history/pieces/foundations-and-logic/theories/LINEAGE.zh.md) 与它所接续的 15 个早期 `theories/` 主题）· [《中华变化论》](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md)（以古典之名重写，与英文本共用同一组 Lean 声明） |
| 2 | **类型、组合与复杂度** · 开放接口组合、压缩树与多层级编码的数学极限在哪里？ | [`daoli-wen-core`](../wen/crates/daoli-wen-core) · [`CausalCompression.lean`](../formal/Dao/Core/Structure/CausalCompression.lean) · [`BLUEPRINT.zh.md`](design/wen-compression-tree/BLUEPRINT.zh.md) | **现役核验**：零预设 Rust 核心与 `CausalCompression.lean`。**开放笔记**：压缩树蓝图尚是设计稿。**外部接触一次，未通过**：字的分类对简单读者读古籍里没见过的搭配只有极小的帮助，没有过事先定的线（[2026-12-22](../empirical/linguistic/shared-roots-code-v1/RESULTS.md)）。 | `Horizon` | [`foundations-and-logic/PIECE.md`](../history/pieces/foundations-and-logic/PIECE.md)（`DaoliUCIC`、`KRWComposition`）· [`language-and-codes/PIECE.md`](../history/pieces/language-and-codes/PIECE.md)（多层级编码论文） |
| 3 | **时空、量子与物理** · 因果结构、信息耗散与多观测者如何给出量子与时空约束？ | [`四柱如何从变化中涌现`](papers/how-four-pillars-emerged-from-change/paper-zh.md) | [有限量子相对熵、再接触与收发维数](design/INFORMATION-AND-TIME.zh.md#integrated-physics)已接入现役证明。[双缝、哥本哈根与波函数的实在性](design/QUANTUM-AND-RECONTACT.zh.md)从旧问接到[返回计数、猜路、控制代价与制备独立性的 Lean 证明](design/QUANTUM-AND-RECONTACT.zh.md#lean)。结论限各自前提，未给出新物理预测。 | `Horizon` *(不得借作对齐证明)* | [`physics-and-quantum/PIECE.md`](../history/pieces/physics-and-quantum/PIECE.md)（`UmegakiDPI`、`PalatiniVariation`、`PowersTypeIIIFactors`、10 篇物理论文） |
| 4 | **生命、演化与生态** · 生命与生态系统如何维系再生条件，一维余裕为何在现实生态中失效？ | [`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md) · [`EBS-SNOW-CRAB-V1`](../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) · [`压缩溢出与范围生成`](papers/compression-spillover-and-scope-genesis/paper-en.md) | **外部接触**：真实生态与生物数据上的预注册败绩与混合结果（`MQ3` 113 个鱼类种群 `0/4`；`UE31b` 面粉甲虫败于变量更少的蛹与成虫；`EV19-v2` 微生物演化盲测 `2 PASS / 1 DEFEATED / 1 REFUSED_VACUOUS_TARGET`；[`EBS-SNOW-CRAB-V1`](../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) Phase 1 前设拒用 & Phase 2 `K1` `DEFEATED`；[`EV18`](../history/pieces/life-and-ecology/empirical/ev18-obligate-mutualism/RESULTS.md) 专性互养公开湿实验数据二次分析 `4/4 PASS`，`H1` 用标定期、非 `L5` 前缀分裂，限定见 [`TESTS.zh.md`](../empirical/TESTS.zh.md#trial-ev18)）。[计数与变分自由能](../formal/Dao/Analysis/Probability/CountEvidence.lean)已接入有限概率。原计数证明见右栏。 | `Evidential`（暴露生态代理/前设失配；**不是**对 `FiniteLog` 分裂前提的形式推导）+ `Horizon` | [`life-and-ecology/PIECE.md`](../history/pieces/life-and-ecology/PIECE.md)（`FreeEnergyReals`、4 份真实生态报告、4 篇生命论文） |
| 5 | **学习与机器学习** · 压缩、稳定性、泛化与后训练几何如何改变可监控性与能力边界？ | [`formal/INDEX.md`](../formal/INDEX.md) · [`MULTI-EIGENVALUE-EOS-TUBE.zh.md`](MULTI-EIGENVALUE-EOS-TUBE.zh.md) · [`empirical/TESTS.md`](../empirical/TESTS.md) | **现役核验**：`Dao.Learning`（`Discrete` 零公理 + `Neural` Mathlib 3 公理）。**外部接触**：5 个开源权重家族、36 个检查点的 GPU 实测（`EX1–EX9`），含败绩与混杂审计（`EX2` 普遍性说法已撤回）。**开放笔记**：多特征值 EoS 分支快照。 | `Evidential`（`EX1–EX9`、Track 1/2）+ `Horizon` | [`learning-and-ml/PIECE.md`](../history/pieces/learning-and-ml/PIECE.md)（`StatisticalLearningBounds`、顿悟/叠加/机器人实证）· [`meos1` 分支快照](../history/branches/meos1-multi-eig-eos-tube-20261210/experiments/multi-eig-eos-tube-lab/RESULTS.md) · 归档边界 `FiniteSampleNonlinearDiscovery`（`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/finite-sample-nonlinear-discovery/FiniteSampleNonlinearDiscovery/ExponentialDegreeAndDriftWall.lean`，见 [`KERNEL.zh.md`](KERNEL.zh.md)） |
| 6 | **语言、《文》与敞镜** · 可核验语言与离线审计工具如何防止「只复述答案」的假闭环？ | [`wen/web/README.md`](../wen/web/README.md) · [`wen/bridges/README.md`](../wen/bridges/README.md) · [`FiniteLogSplitPassesBad.lean`](../wen/bridges/FiniteLogSplitPassesBad.lean) · [`mirror/README.md`](../mirror/README.md) | **现役核验**：原生双核（`daoli-wen-m0` + 4 视图离线 `workbench.html`）、`30` 古典 + `63` 通用零公理《文》↔ `Dao` 桥（[`bridges_ledger.json`](../wen/spec/bridges_ledger.json) · [`general_bridges_ledger.json`](../wen/bridges/general/general_bridges_ledger.json)）、双 WASM 独立判定 + 零导入 Lean WASM32 认证发射器（`4,329 B`）、陈述保真与执行遗漏两本账；Phase C-2/C-3/C-4 `(C)` 遗留栈已归档（活跃 `.wen4` `68→41`）。**外部接触**：敞镜在多轮留出集判负（[`MIR-RRI-2`](../empirical/mirror/real-repo-incidents-v2/RESULTS.md) 误拦良性样本 `9/25`；`MIR-RRI-3` 不利样本拦下 `24`、漏掉 `1`，良性样本误拦 `6`、放行 `19`；[`MIR-RRI-5-BOUNDARY`](../empirical/mirror/boundary-gate-v5/RESULTS.md) 答对 `17/30`，基线 `18/30`，两臂计法不同，见[补记](../empirical/mirror/boundary-gate-v5/ADDENDUM-2026-12-22.md)；`MIR-RRI-5-STATUS-MANIFEST` 误拦 `2/15`，代码留在保护分支，未合入）。单次盲评 [`MIR-RRI-6`](../empirical/mirror/real-repo-incidents-v6/RESULTS.md)（`author-built` `N=56` / 28 配对，总评 **`MIXED`**：`RRI-6A` `INCONCLUSIVE`、`RRI-6B` `INCONCLUSIVE` 且纯散文 14 对 `b=0, c=1` 不支持叠加语义层、`RRI-6C` `PASS` 但 `F_block 8/28` 与 `F_interrupt 22/28` 仍偏高；详见 [`LOOP.md`](LOOP.md) `L10`）。`MIR-RRI-4-EMPIRICAL` 未设过关门限：误拦从 `12/12` 降到 `2/12`，拦下的不利样本也从 `12/12` 降到 `7/12`；`machine-check-log-v1` 提供自动遥测（不测人类理解）。 | `Evidential`（`L3`、`L4`、`L10`） | [`language-and-codes/PIECE.md`](../history/pieces/language-and-codes/PIECE.md)（`CGG4` 证伪与诊断）· [`KERNEL-0` 快照](../history/branches/kernel0-20261211/wen/spec/kernel_vectors/README.md) · [`wen4-syntax-metaphor-ops` 快照](../history/branches/wen4-syntax-metaphor-ops-20261210/wen/README.md) |
| 7 | **对齐与共同治理（当下第一目标）** · 当一种做法越成功越消耗赖以成功的条件，人和 AI 如何在来得及的时候发现并共同改向？ | [协作、生生、元吸引子与博弈](design/COOPERATION-AND-RENEWAL.zh.md) · [谁因此更能独立判断？](design/WHO-CAN-CORRECT-WHOM.zh.md) · [上次反思](design/ALIGNMENT-REFLECTION-2026-12-21.zh.md) · [**`LOOP.md`**](LOOP.md) · [`还来得及吗？`](LIVING-SEED.zh.md#is-it-still-timely) · [`TimelyObservation.lean`](../formal/Dao/Alignment/Theory/TimelyObservation.lean) · [`DecentralizedCompat.lean`](../formal/Dao/Alignment/Theory/DecentralizedCompat.lean) · [`GovFairness.lean`](../formal/Dao/Alignment/Governance/GovFairness.lean) · [`CoAlignment.lean`](../formal/Dao/Alignment/Theory/CoAlignment.lean) · [`BrakeReview.lean`](../formal/Dao/Alignment/Theory/BrakeReview.lean) · [`CompoundingLockIn.lean`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) · [`MultiSeasonRegen.lean`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) · [`Observation.lean`](../formal/Dao/Core/Kernel/Observation.lean) · [`mirror/thermometer.py`](../mirror/thermometer.py) · [`CHECKER-FEASIBILITY.md`](design/thermometer/CHECKER-FEASIBILITY.md) · [`real-llm-alignment-walls`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md) | **现役核验**：零公理边界（`FiniteLog`、`lockedStays`、`BrakeReview`）、`TimelyObservation`、主权治理（`Gov*` 3 端一致）、12-22 主干五模块（`SpineBus`、`GluingObstruction`、`RecursiveUnit`、`OpenRevision`、`MorphismTower`）与 [`SpineSharpness`](../formal/Dao/Test/SpineSharpness.lean)、`nanoda_bin` 双内核回执（[`v1`](../empirical/mirror/nanoda-receipts-v1/README.md) `10/10` `41,449` decls + [`v2`](../empirical/mirror/nanoda-receipts-v2/README.md) `15/15` `8,771` decls，`24` 唯一 Dao 模块，另 Wen/`GeneralCorpus` 第四核回执 <!-- auto:fourth_receipt_decls -->17,495<!-- /auto:fourth_receipt_decls --> decls，<!-- auto:fourth_receipt_targets -->4<!-- /auto:fourth_receipt_targets --> 个目标中 <!-- auto:fourth_receipt_current -->1<!-- /auto:fourth_receipt_current --> 个的源文件仍是核验时的那一份）、操作温度计 `mirror/thermometer.py`；[`OssCommitSplitBridge.lean`](../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean) 隔离于 `DaoQuarantined`。**外部接触**：真机与神经护轨实测（含 `30/30` 击穿、`EX2` 撤回、`deconfound-v3` `B5` 实测 `INCONCLUSIVE`、NOAA 雪蟹 Phase 2 `DEFEATED`、`L5 v6` `SUPPLY_LIMITED` 止于 v6）。**开放笔记**：`organizing-action` 仍是活跃分支。 | **`Evidential`（主闭环）** | [`alignment-and-governance/PIECE.md`](../history/pieces/alignment-and-governance/PIECE.md) · [《大同未来》](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md) · [`organizing-action` 只读快照](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/README.md) |
| 8 | **认知、审美、价值与智慧** · 规范立场从何而来？为什么动力学本身推不出应当与审美？人为什么会珍惜某一种听法？ | [`THEWAY.md`](../THEWAY.md) · [`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`LIVING-SEED.zh.md`](LIVING-SEED.zh.md) · [`COMMONS.md`](COMMONS.md) | **现役核验**：`独 ⊭`（`ParamIndep`）。[心智、善恶与情绪吸引子](design/MIND-ATTRACTORS-HISTORY.zh.md) · [`EMP1-E3` 皮肤电、瞳孔与学习率五项预测均未通过](design/MIND-ATTRACTORS-HISTORY.zh.md#network)。**开放笔记**：[和谐与音乐笔记](design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md)及[历史归档](../history/README.md)中的音乐探索，正面问题仍开放。 | `Evidential`（`独 ⊭` 边界）+ `Horizon` | [`cognition-and-aesthetics/PIECE.md`](../history/pieces/cognition-and-aesthetics/PIECE.md) *(标为 `historical-working-notes / see DE-21, DE-22`)* |

#### 原问 · 回答 · 对手 · 改口条件 · Questions, Answers, Rivals & Falsifiers

| # | 原问 · Original Question | 目前守得住的最强回答 · Strongest Defensible Answer | 仍存活的对手解释 · Surviving Rival | 什么观察会让我们改口 · What Would Change Our Mind |
|---:|---|---|---|---|
| 1 | 只从差异、变化与关系出发，什么是不可再约的生成核？ | 零公理核证明一组**带前提**的律（纤维与 `Closed` 几何、`Gfp` 存续、`BestSound` 统一核、对角缺口）；四柱是索引这些定理的方式。一个单元在哪里守得住、读的人在哪里能断定、它的「身」（`body`）在哪里，出自[同一条算子](../formal/Dao/Core/Kernel/OneOperator.lean)；阻碍、组合与开放各有自己的前提，不由它得出。纯关系本身什么也不禁止，资源耗竭须另加数量前提。 | 四分法反映的是我们的建模选择与库的书写历史；另一组原语可能同样好地索引这些结果。 | 出现一类不能归入四柱的阻碍；或一个更简单的原语把两柱真正折成一条定理；或另一种索引用更少前提推出更多。 |
| 2 | 开放接口组合与压缩的数学极限在哪里？ | 不放大间距的步骤复合后仍不放大；微观可投影、宏观可提升时双尺度轨迹严格一致；这些在 Lean 与 Rust 中实现。 | 这些多是数据处理不等式与互模拟的已知结论换了说法；压缩树可能不比标准编码多出预测力。 | 压缩树在留出的真实语料上给出标准编码给不出的预测，并经受检验；反之若不胜基线，就降为记号。2026-12-22 先试了其中一小部分，只问单个字的分类。它没有过事先定的线（[结果](../empirical/linguistic/shared-roots-code-v1/RESULTS.md)），就读古文而言，这些分类现在只算记号。整棵压缩树还没有试过。 |
| 3 | 因果结构与多观测者如何约束量子与时空？ | 已知定理（相对熵单调、Palatini 变分、III 型因子）在各自前提下机检复现。 | 四柱对物理的读法只是注解，没有增加物理内容。 | 由框架推出一条与标准量子力学或广义相对论不同、可检验的预测；或发现这一读法误述了已知物理。 |
| 4 | 生命如何维系再生条件，一维余裕为何失效？ | 在受测生态数据上，冻结预测暴露出不同层面的模型失配，败绩完整保留（`MQ3` `0/4`、`UE31b` 败给更少变量类、`EV19-v2` `H1` 拒评 & `H2` 败绩、`EBS-SNOW-CRAB-V1` 闭湾前设拒用及 Phase 2 `K1` `DEFEATED`）。这不等于从实证推出了 `FiniteLog` 的分裂前提；分裂是否存在须逐案辨认。 | 失败来自数据质量、模型设定或所选系统，而非标量余裕的普遍脆弱；多维指标或更好的单一指标也许可行。 | 一个标量余裕在多个独立生态系统上、于样本外稳定预测再生；或多维指标同样失败，说明问题不在维数。 |
| 5 | 后训练如何改变可监控性？ | 36/36 个检查点的内部表征能线性区分评估与部署措辞；后训练放大了对这类措辞的敏感。`Qwen2.5-7B` 剥离标签后的残留主要是词汇敏感：16 对中只有 2 对剥离后仍有字面差别，约 87.5% 来自一个多出的词。 | 测到的是对特定提示词的敏感，不是与可监控性相关的「评估感知」；探针可分性也可能只读到表层词元。 | 在大量措辞独立、剥离后的提示对上差距仍在（支持评估感知）；或在改写后消失（坐实词汇敏感）。 |
| 6 | 可核验语言能否防止「只复述答案」的假闭环？ | 双 WASM 独立判定 + 零导入 Lean WASM32 认证发射器拒绝复述与篡改；类型化片段内的检查立得住，自由散文与无参照数字处仍有盲区（如散文漏放、良性误报）。 | 保证只覆盖类型化片段；更简单的结构化表单加人工复核也许同样有效。 | 敞镜的标记在实际使用中改变不了任何决定；或类型检查通过、伤害却大量经由散文发生。 |
| 7 | 当成功消耗自身条件，人和 AI 如何及时改向？ | 前缀相同而安全相反时，不误报的前缀警报必漏其一；满足前提下进入 `Locked` 的规则在任何读取节奏下都保持锁入；正门槛下启用刹车后，表决撤销不可达，只能靠到期解除。真机上动作滞后与探针混叠都击穿过护轨。 | 真实机构与模型未必满足这些前提，锁入可能被模型外的行动者打破；部分护轨成绩有混杂（`EX2` 普遍性已撤回）。 | 在前提成立时观察到锁入自行解除；或去混杂的 `EX2` v3 给出与现结论不同的结果；或外部停止位在真实链路上按时送达并改变结局。 |
| 8 | 规范与审美从何而来？人为什么珍惜某种听法，又怎样把它传下去？ | 不随立场变化的动力学推不出依赖立场的目标；无不动点变换下必有对角缺口；只读最后一步分不开两种终止感。**识别一种模式、珍视它、传下它是三件事**，后两件仍是开放的正面问题，不只是禁区。 | 熟悉度（多听即多喜）就能解释偏好，无须更多结构；或识别本身已足以传承。 | 一个模型让主体从自己可达的经历中长出对某种听法的珍视，而不预先写入这份价值，并能对上听者的判断；或熟悉度单独即可预测同样的判断。 |

### 冷启动读者 5 分钟导览 · Cold-Start 5-Minute Reading Path

1. **先读全局一页纸，再动手**：[`THE-WHOLE-PICTURE.zh.md`](THE-WHOLE-PICTURE.zh.md) 说清什么站得住、什么败了。然后打开 [`还来得及吗？`](LIVING-SEED.zh.md#is-it-still-timely) 跑通 10 分钟实据温度计，或打开 [`docs/LOOP.md`](LOOP.md)，3 分钟看清哪些核验已落地、哪些真实难题仍敞开。
2. **看清形式主干的中心，再看它的两道边界**：先读 [`formal/README.md`](../formal/README.md) 开头五句话和 [`OneOperator.lean`](../formal/Dao/Core/Kernel/OneOperator.lean)（一个过程、一扇窗、一道守卫，同一条算子），再读 [`formal/Dao/Core/Kernel/FiniteLog.lean`](../formal/Dao/Core/Kernel/FiniteLog.lean)（模世之界 `验 ⊭`）与 [`THEWAY.md`](../THEWAY.md) / [`formal/Dao/Core/Kernel/Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean)（律义之界 `独 ⊭`）。
3. **带记忆进入全景，避开已知红牌**：用 `python3 -B -O history/query.py --red-cards --limit 10` 或 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) 扫过 <!-- auto:de_range -->DE-01..DE-40<!-- /auto:de_range --> 永久禁区，再用 `python3 -B -O history/query.py <关键词>` 检索历史组件与退休声明（`RET-*`）。

---

## 主题导读与历史里程碑 · Guides & Milestones

### (A1) 主干必读 · Core Spine & Front Doors

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**`LOOP.md`**](LOOP.md) | EN | **对齐诚实核对账本（11 行）**：4 腿核验自检（`formal`/`empirical`/`runnable`/`fidelity`）与敞开欠账 |
| [**`LIVING-SEED.zh.md`**](LIVING-SEED.zh.md) · [**`LIVING-SEED.md`**](LIVING-SEED.md) | 中文 · EN | **一体之言与 10 分钟实作入口**：从同一份记录能容许的不同后果，谈 AI 对齐与共同判断 |
| [**`KERNEL.zh.md`**](KERNEL.zh.md) · [**`KERNEL.md`**](KERNEL.md) | 中文 · EN | **10 章形式数学核导读**：从单个观测单元 `Triple`/`ZiCore` 经同一条算子 `BestSound` 与有人选择时的 `CanKeep`，再经 `SpineBus`、`RecursiveUnit`、`GluingObstruction`、`MorphismTower`、`OpenRevision` 到 `验 ⊭`/`独 ⊭` 与四层主干 |
| [**`../formal/README.md`**](../formal/README.md) · [**`../formal/INDEX.md`**](../formal/INDEX.md) | EN | **Lean 4 主干一页入口与全自动模块总表**：五句话说清理论、阅读次序、<!-- auto:sub_namespaces -->22<!-- /auto:sub_namespaces --> 子命名空间、构建命令、隔离证据与自动清单 |
| [**`SDK.md`**](SDK.md) | EN | **怎样使用这些证明**：算一个小例、从别的 Lean 项目引用、按需要找定理 |
| [**`design/README.md`**](design/README.md) | 中文 · EN | **分层设计档案索引**：区分现役规格、定日审阅与历史/已取代蓝图 |
| [**`LIVING-INQUIRY-WHOLE-PICTURE.zh.md`**](design/LIVING-INQUIRY-WHOLE-PICTURE.zh.md) | 中文 | **活探究完整图景总账**：六环四列回收、三线谱系纠偏、红牌/败绩保留与 Path-A 真断口判定 |
| [**`DYNAMICS-ATLAS-QUICKREF.zh.md`**](design/DYNAMICS-ATLAS-QUICKREF.zh.md) | 中文 | **动力学图集一页速查**：八族 272 条动力学归档速查、四级出口与 `drops`、`JOINS` 不完备披露及 `LinearBlankets`/3 态残差反例 |
| [**`COMMONS.md`**](COMMONS.md) | 中文 · EN | **共同署名与开放协作记录**：人与 AI 共同推演的署名与透明溯源原则 |
| [**`KEYS.toml`**](KEYS.toml) | TOML | **稳定键命名空间登记表**：供 `history/query.py --refs <KEY>` 实时派生反向链接 |

### (A2) 专题活导读 · Thematic Living Essays

#### 对齐、改判与求真接续 · Alignment, Revision & Renewing Inquiry

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**愿何以生，又何以自更？**](design/CONCERN-AND-REVISION.zh.md) | 中文 | 从独 ⊭ 追到[一个人的改判何时能生效](design/CONCERN-AND-REVISION.zh.md#ballot)，再试[把修订交给下一人复查](design/CONCERN-AND-REVISION.zh.md#review)，到[真正要用时重新查证](design/CONCERN-AND-REVISION.zh.md#at-use)，再看[两份示范都做不到时还能接出什么](design/CONCERN-AND-REVISION.zh.md#choice-examples)，以及[只听成否还要问什么](design/CONCERN-AND-REVISION.zh.md#binary-feedback) |
| [**这一回查清了，下一回还靠什么求真？**](design/RENEWING-INQUIRY.zh.md) | 中文 | 从校准和共同失实，到[下一人最少得接到什么](design/RENEWING-INQUIRY.zh.md#renew)，再回到 Q10 的勘误 |
| [**在什么意义上，越过认知边界就无法求真？**](design/INQUIRY-BOUNDARY.zh.md) | 中文 | 两句话都留下了，暂缓时最新的是哪一句？从一次性原件追到[有限记录完全相同，可学性却相反](design/INQUIRY-BOUNDARY.zh.md#model) |
| [**还来得及改，为什么已经查不清了？**](design/REVISION-WINDOW.zh.md) | 中文 | 从取件重放和两稿邮费，追到[同一次选择里的辨认、时限和下一人的改向权](design/REVISION-WINDOW.zh.md#together) |
| [**还能查什么，谁来得及查？**](design/KEEPING-INQUIRY-OPEN.zh.md) | 中文 | 解释已经一致，怎样找出它们共同漏掉的经过？从解除暂缓到[交给后来人哪两份](design/KEEPING-INQUIRY-OPEN.zh.md#originals) |
| [**谁是「我们」，共同的未来有多长？**](design/SHARED-HORIZONS.zh.md) | 中文 | 从关系中的我到共同改向。看得远、等得起、到时还有谁能改？ |
| [**当我们说「受到了损害」，这个「我们」是谁？**](design/SITUATED-SELF.zh.md) | 中文 | 两港都守约，同一个人却能一直等。无我、无常、相依怎样改变一次判断？ |
| [**生生之界，也有平常的位置**](design/BEING-AND-POSSIBILITY.zh.md) | 中文 | 从多一格补给反而排不了班，到交界上的选择、长期收支与普通存在。何时总余量相同，却少了一个能接手的人？ |

#### 理性、信号、交接与数学主线 · Signals, Handoff & Mathematical Direction

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**理性怎样在彼此之间生出来？**](design/REASON-AND-SIGNALS.zh.md) | 中文 | 从两次路过如何改变以后谁还肯走，到[市民回复](../empirical/human/kampala-reports/README.zh.md)、[取件重放](../empirical/agents/signal-reception/README.zh.md)与[反馈干预](../formal/Dao/Alignment/Theory/SignalResponse.lean)。为何有来有回仍会一起走偏？ |
| [**我们办到了，后来的人还等得到吗？**](design/FIVE-QUESTIONS.zh.md) | 中文 | 接着[理性五问](design/REASON-AND-SIGNALS.zh.md#five)，从一封回信能改变什么，到未收到成败消息时如何给每个来者相同的期限。[看见第二个人，究竟改了什么？](design/FIVE-QUESTIONS.zh.md#scope)含 Lean 证明和两位 AI 的试读 |
| [**不必知道永远，今天能辨到哪一步？**](design/UNCERTAINTY-AND-CONCERN.zh.md) | 中文 | 自保能解释多少？从同一张航表到预先为回信付费，追问对方的遭遇怎样进入我的判断。 |
| [**雷落下以前，只剩一种，还能有后来吗？**](design/UNFORESEEN.zh.md) | 中文 | 同样的四种版本，面对不同的损失，哪一批能接续？[分叉的代价](design/UNFORESEEN.zh.md#price)与[撤件重建](design/UNFORESEEN.zh.md#routes) |
| [**接手时，哪一句值得问？**](design/ONE-REPLY.zh.md) | 中文 | 从四条赛程看哪些消息可以省，哪一句的代价会让下一代失守 |
| [**今天的选择，给后来者留下什么？**](design/MATHEMATICAL-DIRECTION.zh.md) | 中文 | 七条线合看一个数学问题。何时能共用一种做法，何时需要更多消息，何时只有分工才行？ |

#### 学习、自我与生成基础 · Learning, Self & Generative Foundations

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**变化何以保留生成的可能**](design/REDISCOVERING-CONCEPTS.zh.md) | 中文 | 重新发现基本概念。由[一位记忆](design/REDISCOVERING-CONCEPTS.zh.md#memory)追到[两次相同的失败](design/REDISCOVERING-CONCEPTS.zh.md#feedback)，再回到[面粉甲虫](design/WHEN-A-DIFFERENCE-MATTERS.zh.md)与实际交接。 |
| [**消息没有透露答案，为什么能改变结局？**](design/INFORMATION-AND-TIME.zh.md) | 中文 | 从 KL 散度与多元，到[预告的价值](design/INFORMATION-AND-TIME.zh.md#timing)、[相位](design/INFORMATION-AND-TIME.zh.md#waves)、[熵增](design/INFORMATION-AND-TIME.zh.md#arrow)和 27 处引文的交接 |
| [**我教会你以后，你还教得了别人吗？**](design/LEARNING-TO-TEACH.zh.md) | 中文 | 同样四份示范，学会同一种办法，为什么只有一边传得下去？把代价算到新人回头纠正前人，再换掉交接的读法。 |
| [**我在学习，那个「我」又怎样改变？**](design/SELF-IN-LEARNING.zh.md) | 中文 | 连今天的全部答复都相同，遇到同样的纠正，明天仍可能走向不同。追问我对自己的理解怎样参与下一次学习。 |
| [**连我也在变，凭什么说我变得更好了？**](design/WHEN-I-CHANGE.zh.md) | 中文 | 从相反的习惯重学，找出还缺根据的判断。再问两代人都认可的改进会漏掉谁的损失。 |
| [**在什么情形下，我凭什么说自己学得更好了？**](design/LEARNING-IN-CONTEXT.zh.md) | 中文 | 多种解释始终分不清，能否找到都行得通的行动？用两套渔季训练记录分开「进步多少」和「今天交给谁」。 |

#### 心智、体验、他心与良知 · Mind, Experience & Intersubjectivity

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**听见一句「停一下」，我们知道了什么？**](design/EXPERIENCE-AND-EVIDENCE.zh.md) | 中文 | 从一次求停到两份相同的「7 降到 3」，哪些比较经得起更换刻度？无法比较两人的体验时，如何安排两座岛的末班船？ |
| [**心智、善恶与情绪吸引子，我们已经走到哪里？**](design/MIND-ATTRACTORS-HISTORY.zh.md) | 中文 | 从「触、受、感、现、报」到关切怎样学来。找回九族吸引子与认知、神经网络的旧图，复核人体数据五项败绩的范围。 |
| [**当世界和预想不同，什么在痛，什么在学？**](design/COGNITION-AND-PAIN.zh.md) | 中文 | 回到四月的辨认与预测误差猜想。复算运动学习、贝叶斯推断与时序反例，追问一次选择怎样决定下次谁还在评判。 |
| [**两个人都在改变，怎样知道自己懂了对方？**](design/MIND-IN-RELATION.zh.md) | 中文 | 从同事的纠正到彼此改变判断。核对他心、共情、嫉妒与元吸引子的原证，区分共同改口和理解对方。 |
| [**当对方可以不回答，我们还能及时照顾到谁？**](design/MIND-COMPLETENESS.zh.md) | 中文 | 一份四格排程分开早问、迟问和不问。把拒答者算回去，核对多轮互知、五人报告与非线性反应的充要条件。 |
| [**当我一直在想同一个问题，究竟是什么延续了下来？**](design/MIND-GENESIS.zh.md) | 中文 | 从持续注意和心流追到情绪、自我理解与共同纠错。用一个会把方向看反的比较，分清谁留下来、从什么时候开始计时。 |
| [**别人只点了一下，我怎么自己就看出了道理？**](design/RECOGNIZING-REASONS.zh.md) | 中文 | 从阳明论良知和儿童的反驳，问什么时候照顾了自己，别人也仍有机会发现我错了。 |

#### 语言、道理表达与《文》 · Language, Reason-in-Use & *Wen*

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**让道理自己表达道理**](design/REASON-IN-USE.zh.md) | 中文 | [补一行，换一个条件](design/REASON-IN-USE.zh.md#try)。同一份文件交给网页、Mirror 和 Lean 重放，追到下一次选择 |
| [**汉字与文言的组合地图**](design/CHINESE-COMPOSITION.zh.md) | 中文 | 从《采薇》的两个「莫」读到两次问答，再[回看《文》的拓扑变换](design/WEN-COMPOSITION.zh.md)。含可重放的反例 |
| [**什么可以合成一个，什么时候必须分开？**](design/COMPRESSION-AND-CHARACTERS.zh.md) | 中文 | 压缩这条线以前做过什么，数学答得了哪些，汉字的分与合又说明什么。含撤回的测试与还没读到的材料 |
| [**《文》怎样从已有的理生出新字？**](design/WEN-GENERATION.zh.md) | 中文 | 同一对次数如何因接法而成加、乘、幂。拿掉所有自定名，重放[原生证明](../wen/examples/iteration.wenz)。再问什么样的名本身能作算子 |
| [**让《文》自己选一问**](design/WEN-INDUCTION.zh.md) | 中文 | [藏一条约定试试](../wen/examples/induction/README.zh.md)。从匿名答复学出哪些位置共用，拿排练的字去写转接线。第八问怎样推翻七问后的唯一解释？ |
| [**从少数字生出整门《文》**](design/WEN-FROM-FEW.zh.md) | 中文 | 怎样从「取」推得「同」？[藏一堆票试六问](design/WEN-FROM-FEW.zh.md#try)，再看合字如何带着条件回到下一次推演 |
| [**《文》的数学本性**](design/WEN-MATHEMATICAL-NATURE.zh.md) | 中文 | 写下、证明、运行与接着用时，哪些区别必须保留？原问与三个检验，论文暂缓 |

### (B) 定日历史里程碑（路径冻结，正文存史） · Dated Historical Milestones

| 文档 | 语言 | 历史定位（现役真相请见上表） |
| :--- | :---: | :--- |
| [**`BREAKTHROUGH.zh.md`**](BREAKTHROUGH.zh.md) · [**`BREAKTHROUGH.md`**](BREAKTHROUGH.md) | 中文 · EN | 2026-12-10 里程碑综合快照：一动、元、道的早期分工与前提 |
| [**`ONTOLOGY-100.zh.md`**](ONTOLOGY-100.zh.md) | 中文 | 2026-12-10 v1.0 早期本体综合稿（保存四律、子与蕴的早期阐述） |
| [**`REVIEW-2026-12-11.md`**](REVIEW-2026-12-11.md) | EN | 2026-12-11 切仓期代码库审阅与复现记录快照 |
| [**`ORIGINAL-QUESTIONS-AUDIT.zh.md`**](ORIGINAL-QUESTIONS-AUDIT.zh.md) | 中文 | 2026-12-16 原问回看与偏题审计基线（对照早期原问与现役主干/实证落差）。另见[引文今昔对照](design/CONCERN-AND-REVISION.zh.md#named-citations)与[Q10 表决撤销勘误](design/CONCERN-AND-REVISION.zh.md#quorum-correction) |
| [**`MULTI-EIGENVALUE-EOS-TUBE.zh.md`**](MULTI-EIGENVALUE-EOS-TUBE.zh.md) · [**`MULTI-EIGENVALUE-EOS-TUBE.md`**](MULTI-EIGENVALUE-EOS-TUBE.md) | 中文 · EN | 多特征值 EoS 锥投影与亚矫顽稳定管专题说明（对应 `Dao.Learning.Neural.EoS*`） |

---

## 主论文 · Primary Papers (<!-- auto:primary_papers -->17<!-- /auto:primary_papers --> Manuscripts)

- **[KL 散度在这个世界的本质](papers/the-nature-of-kl-divergence/paper-zh.md)**（中文） · 一次观察替什么解释添了多少根据，今天的选择怎样改变后来人还能拿到的证据？[历史原件、现役证明与反例](design/INFORMATION-AND-TIME.zh.md#integration)
- **[残差连接在这个世界的本质](papers/the-nature-of-residual-connections/paper-zh.md)**（中文） · 今天看不出的两格之差，明天谁还用得上？[六个起点的复算](papers/the-nature-of-residual-connections/verify_examples.py) · [PT2 为什么撤回必要性判断](../empirical/synthetic/pt2-revisit/README.zh.md)
- **[同一次失败，为什么只改了这一处？](papers/learning-to-change/paper-zh.md)**（中文） · *（已收窄并重建，原模型不可作一般结论引用）* 从一次没有改变答案的成功，追到[保留重学机会所需的四种状态](papers/learning-to-change/paper-zh.md#capacity)和[改变了的证据](papers/learning-to-change/paper-zh.md#evidence)。原二至六节固定来件 `010`、两盘、每格两位且无噪声；重建见文末第九节 [EligibilitySNR](../formal/Dao/Analysis/Dynamics/EligibilitySNR.lean) 与判负的 [Exp 1](../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)（`F4a`/`F4b` `DEFEATED`）。
- **[两处都听见了，为什么能分开改？](papers/how-roles-form/paper-zh.md)**（中文） · *（已撤回原脉冲分工读法并重建）* [一次成功抹掉哪一位](papers/how-roles-form/paper-zh.md#erase)，怎样反过来限制所有可行分工？[总定理和干预](../formal/Dao/Alignment/Quarantined/SharedPulse.lean)（原二至六节靠无余量四态/二着色/奇数无噪声脉冲构造，已撤回原脉冲分工读法，仅留 $k$ 角色冲突图着色组合形状；重建见文末第八节 [SymmetrySplitting](../formal/Dao/Learning/Neural/SymmetrySplitting.lean) 与 [Exp 2](../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)）。
- **Real-LLM Alignment Walls & Resident Guard (5 open-weight families, 36 checkpoints, honest defeats & offline `EX9` erratum included):**
  [`papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)
- **Beyond Instrumental Convergence & Second-Order Capture (finite-MDP Turner orbits, Blackwell refinement, and endogenous escalation):**
  [`papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md`](papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md)
- **Theoretical Limits of Alignment, the Open Mirror, and Human–AI–Ecology Co-Alignment (synced §5.5 distinguishing archived vs. live brake processes):**
  [`papers/alignment-limits-and-co-alignment/paper-en.md`](papers/alignment-limits-and-co-alignment/paper-en.md)
- **Compression Spillover, Finite-Prefix Undecidability, and Neural Care Cliffs:**
  [`papers/compression-spillover-and-scope-genesis/paper-en.md`](papers/compression-spillover-and-scope-genesis/paper-en.md)
- **Unified Compositional Alignment Synthesis (Master Index — `EN` / `中文`):**
  [`papers/unified-theory-of-compositional-alignment/paper-en.md`](papers/unified-theory-of-compositional-alignment/paper-en.md) · [`paper-zh.md`](papers/unified-theory-of-compositional-alignment/paper-zh.md)
- **从无前提的变化与结构到四根不可约支柱（How Four Irreducible Pillars Emerged From Nothing But Change and Structure — Internal Chronicle):**
  [`papers/how-four-pillars-emerged-from-change/paper-zh.md`](papers/how-four-pillars-emerged-from-change/paper-zh.md) · [`EN`](papers/how-four-pillars-emerged-from-change/paper-en.md) · [`README`](papers/how-four-pillars-emerged-from-change/README.md)
  *关系：在 `RelationalNecessity.lean` 的明示前提下证得（Proves-under），并为四柱定理索引提供动机（Motivates）；不证明任何动力学都必然分成四根正交支柱。*
- **多尺度《文》动力学与现代汉语双音节复合词（Multiscale Dynamics of Executable *Wen* and Chinese Disyllabic Compounds — `中文` / `EN`):**
  [`papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md) · [`EN`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md) · [`README`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/README.md)
- **注意与压缩的本质（The Nature of Attention and Compression — Emergent Focus, Operator Leverage, and Automated Inattention):**
  [`papers/nature-of-attention-and-compression/paper-zh.md`](papers/nature-of-attention-and-compression/paper-zh.md) · [`EN`](papers/nature-of-attention-and-compression/paper-en.md) · [`README`](papers/nature-of-attention-and-compression/README.md)
- **文、象、场与开放不动点（Weaving Field-Images and the Open Fixed Point — `中文` / `EN`):**
  [`papers/intersubjective-field-and-open-fixed-point/paper-zh.md`](papers/intersubjective-field-and-open-fixed-point/paper-zh.md) · [`EN`](papers/intersubjective-field-and-open-fixed-point/paper-en.md) · [`README`](papers/intersubjective-field-and-open-fixed-point/README.md)
- **无常、生成与活智能（Impermanence, Becoming, and Living Intelligence — `中文` / `EN`):**
  [`papers/impermanence-becoming-and-living-intelligence/paper-zh.md`](papers/impermanence-becoming-and-living-intelligence/paper-zh.md) · [`EN`](papers/impermanence-becoming-and-living-intelligence/paper-en.md) · [`README`](papers/impermanence-becoming-and-living-intelligence/README.md)
- **什么是智能，为什么神经网络有效（What Is Intelligence and Why Neural Networks Work — `中文` / `EN`):**
  [`papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md`](papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md) · [`EN`](papers/what-is-intelligence-and-why-neural-networks-work/paper-en.md) · [`README`](papers/what-is-intelligence-and-why-neural-networks-work/README.md)
- **智能的三重开放前沿（The Three Open Horizons of Intelligence — `中文` / `EN`):**
  [`papers/three-open-horizons-of-intelligence/paper-zh.md`](papers/three-open-horizons-of-intelligence/paper-zh.md) · [`EN`](papers/three-open-horizons-of-intelligence/paper-en.md) · [`README`](papers/three-open-horizons-of-intelligence/README.md)
- **动态层论认识论与开放多智能体非亲缘防癌协议（Dynamic Sheaf Epistemology and Non-Kin Anti-Cancer Protocol — Preprint v4.0）:**
  [`paper_full.md`](papers/dynamic-sheaf-anticancer-dynamics/paper_full.md) · [`README.md`](papers/dynamic-sheaf-anticancer-dynamics/README.md) · [`架构与审校档案`](design/unified-dynamics-foundation/README.md) · [`17 组实验沙盒`](../empirical/synthetic/unified-dynamics-lab/README.md)
  *证据定位：合成动力学、PyTorch 神经探针、公开 `GSE147405` 癌细胞 EMT 转录组与有界实时 LLM 沙盒（不含 `.lean` 形式化；独立于 `formal/Dao` 零公理主干与开源权重 GPU 门禁）。*

---

## 现场核验入口 · Verify Offline Yourself

- [**对齐闭环主账本 (`docs/LOOP.md`)**](LOOP.md) — 实时追踪 `L1–L11` 四腿核验状态。
- **公开规范立场（`独 ⊭`）：** [`../THEWAY.md`](../THEWAY.md)
- **离线自证活文浏览器与 CLI：** [`../wen/web/README.md`](../wen/web/README.md)
- **日常敞镜（Open Mirror）CLI / Web / MCP：** [`../mirror/README.md`](../mirror/README.md)
- **凝练 Lean 4 零隐藏公理主干：** [`../formal/README.md`](../formal/README.md) · [`../formal/INDEX.md`](../formal/INDEX.md)
- **实证与公开败绩总簿：** [`../empirical/TESTS.md`](../empirical/TESTS.md) · [`../empirical/TESTS.zh.md`](../empirical/TESTS.zh.md)
- **可浏览历史组件与全史图谱：** [`../history/README.md`](../history/README.md)（已解包脱敏 A/B 组件 + Tier-4 退休声明库 + 离线考古图谱，`.ignore` 默认静音）与 [`../history/RAW-ARCHIVE.md`](../history/RAW-ARCHIVE.md)（只读 git 标签 `archive/v1-final` 与 `refs/salvage/*`）。
