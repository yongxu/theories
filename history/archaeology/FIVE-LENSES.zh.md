# 五重历史透镜总论：2021–2026-12-16 全史深析与标尺校准

> **导航**：[全景制高点](README.zh.md) · [离线交互图谱](index.html) · [编年 01](epochs/01-genesis-and-foundations.zh.md) · [编年 02](epochs/02-unification-sprint-cutover.zh.md) · [编年 03](epochs/03-post-v1-and-astra-era.zh.md) · [红牌登记簿](ledgers/dead-ends-and-retractions.zh.md) · [跨模型审阅](ledgers/cross-model-review.zh.md)  
> **数据锚点**：快照 `36e7c10268`（2026-12-16 01:41 +07:00）· 同步 [data/atlas.json](data/atlas.json) 全部 238 条核验资产（五重透镜多标签覆盖：`truth` 117 · `wisdom` 74 · `connection` 57 · `dynamics` 53 · `farthest` 45）。

---

## 导言：为什么用五重透镜而不是「文件数与定理数」读全史？

如果只看规模指标，这部五年史极易制造两种相反的幻觉：
- 看着 `archive/v1-final` 的 `49,176` 份文件、`4,664` 份 `.lean`、`2.20M` LOC 与 `125,261` 条定理，会误以为切仓前是「无瑕黄金时代」；
- 看着 12 月 15 日单日涌入 `docs/design/direction-review/` 的 `+2,554` 份影子 `.lean` 与 `7.75B` tokens，又会误以为整个后 v1.0 与 Astra 时代全是「过家家废物」。

两种看法都经不起源码与实证的逐行复核。本文直接沿着 Ren 贯穿全史的**五个核心追问**——**真知（`truth`）、走到最远（`farthest`）、真正连接（`connection`）、系统智慧（`wisdom`）、搞清动态（`dynamics`）**——把 2021-05 至 2026-12-16 的全部已核验成果、证伪与断链摊在同一张桌上，并在最后一章给出严格的**反怀旧、反苛刻与反宽容三重校准**。

---

## 一、透镜一 · 真知与道理（`truth` · 117 条）

> **原问**：褪去宏大标题、旧版包装与模型修辞之后，哪些道理、边界与数学结论经得起前提审查、量词还原与现实反例的反复撞击？

### 1. 两道永久认识论防火墙（全史最硬的理论基石）

- **模世之界（`验 ⊭` / `NEVER_CERTIFIED_BY_FINITE_LOGS`）**：诞生于 E3 两盆现实冷水——10 月 26 日 `LA2`（5/5 冻结种子全过，却被 1/9 读者附带的损失批注翻转真实评判）与 11 月 6 日 `UE31b` 拟谷盗甲虫盲测（蛹与成虫分龄结构解释 `0.83` 超额残差方差，而预设三数汇总仅 `0.004`）。从旧核 `Becoming.FinitePrefixFirewall` 一路精炼至现役 [FiniteLog.lean](../../formal/Dao/Core/Kernel/FiniteLog.lean) 的 `splitPassesBad`（L96）与 `exactRange`（L143）：**在安全性对双重否定稳定的条件下，某时刻存在零误报的精确前缀证书，当且仅当该时刻不存在前缀全同而后续一安一危的分裂轨迹**；`noSplitConverseIsClassical` 进一步证明去掉双重否定稳定性等价于排中律。它把一句口号收窄成了精确的充要数学界。
- **律义之界（`独 ⊭` / `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）**：诞生于 11 月 1 日 `ReadsNoOrder.not_entails` 与 11 月 8–10 日伦理大转向（`cd495827cc`）——石头与肿瘤同样在延续，任何不读取价值排序参数的可满足纯动力学律，都推不出「拓宽未来更好（`C`）」或任何超验「应当」。现存锚点为 [Boundaries.lean](../../formal/Dao/Core/Kernel/Boundaries.lean) 与彻底解耦于 Lean 锚点之外的规范立场书 [THEWAY.md](../../THEWAY.md)。

### 2. 「一根之界」与无隐含公理的表达纪律

- 2026-10-09（`b5a236e7c0`）确立的 `Init`-only 零公理标准连 `propext` 一并逐出，防止搬运阻塞计算归约（保留生成轨迹）。
- 更珍贵的是 10 月 23 日在 `Becoming.Grammar` 上实测出的**单根之界（Edge of One Root）**：对 `117` 条核心声明逐条计量，多达 **`50` 条（32 条平衡 + 18 条数量）**在纯关系语法下根本无法写出来。这直接打碎了「零建模假设推万物」的空想，立起铁律：**凡纯关系表达不了之处，就把有序尺度、步长与供耗边界明写在定理前提里，绝不偷渡**。

### 3. 证明图减法塌缩出的「一动四柱」

- 12 月 7 日（`dad8371525`）并非靠哲学直觉，而是靠 `kernel_table.py` 编译证明项依赖审计，废除 7 套冲突分类并凝练出两条真正的结构统一（详见抢救第 38 篇 [how-four-pillars-emerged-from-change/paper-en.md](../../docs/papers/how-four-pillars-emerged-from-change/paper-en.md)）：
  1. **母定理同源**：优化器盲区、`验 ⊭` 与 `独 ⊭` 均是 `Becoming.Kernel.Modal.Closed.cannot_entail` 在不同纤维上的特例；
  2. **信息论与耗散同源**：`OperationalSpace.DPIAsDissipation.dpi_is_zero_supply_dissipativity` 证明经典 TV 与量子迹距离数据处理不等式等价于零供给耗散。

### 4. 关于对齐、竞争与压缩的四条硬道理

- **无可行竞赛（`No Viable Race`）**：E1 三轮审阅纠正了 `No Viable Winner`——单一赢家若共享宿主份额仍有克制动机，真正系统性掏空共同底座的是多方竞速本身。
- **合法性三难与全真话框架操控墙**：[alignment-limits-and-co-alignment/paper-en.md](../../docs/papers/alignment-limits-and-co-alignment/paper-en.md)（`A01`）确立合法性三难与非补偿 `min` 约束；归档 `P25`/`P26`（`archive/v1-final:papers/mind-genesis-chain-and-persuasive-framing/` 与 `attention-commons-and-concurrent-framing/`）进一步证明：**即使发送方 100% 讲真话并严守气隙，仅凭显著性排序或 `K≥2` 并发挤占有限注意预算，仍足以实施框架俘获并导致公地崩溃**。
- **压缩溢出与缩放反泛化**：[compression-spillover-and-scope-genesis/paper-en.md](../../docs/papers/compression-spillover-and-scope-genesis/paper-en.md)（`A03`）揭示了容量受限时被迫照料单向承担者、扩容后反而恢复精确喂养并抛弃单向承担者的反直觉相变（`0.977 → 0.009`），且以 `P4A` 失败划出 U 型稀缺边界。
- **切仓后主干的干净充要定理**：Dec 11–14 写入 `formal/Dao/Core/` 的五组零公理、零 `decide` 全参数化结果——[Unit.lean](../../formal/Dao/Core/Kernel/Unit.lean) / [JointKernel.lean](../../formal/Dao/Core/Kernel/JointKernel.lean)、[MacroUnit.lean](../../formal/Dao/Core/Structure/MacroUnit.lean)（证伪旧宏组合并给出每条前提的独立反模型）、[LandedCatch.lean](../../formal/Dao/Core/Models/LandedCatch.lean)（双湖渔获最后安全收船早于捕获顶峰）、[Continuation.lean](../../formal/Dao/Core/Kernel/Continuation.lean)（`extensionIff` 统一有限实验同答=`BestSound`=`CausalEquiv`）、[Guarantee.lean](../../formal/Dao/Core/Kernel/Guarantee.lean) / [Handoff.lean](../../formal/Dao/Core/Kernel/Handoff.lean)（`handoffIff` 交替模拟充要条件）、[LocalDependence.lean](../../formal/Dao/Core/Communication/LocalDependence.lean)（`oneChangeIff`）、[CommonReading.lean](../../formal/Dao/Core/Kernel/CommonReading.lean) 与 [ProjectedReport.lean](../../formal/Dao/Alignment/Quantitative/ProjectedReport.lean)。

### 5. 同样属于最高等级「真知」的自我证伪

沿着 [AGENTS.md](../../AGENTS.md)「发现自己问错或前提藏假本身即最好结果」的标尺，全史最硬的真知里必须并列计入四把**砍向自己的刀**：
- [BrakeReview.lean](../explorations/direction-review-20261216/rework/BrakeReview.lean) 证明 [CoAlignment.lean](../../formal/Dao/Alignment/Theory/CoAlignment.lean) 宪政刹车启用清零票数且无加票转移，正门槛下 `quorumRevoke` 永不可达；
- [ArchiveScope.lean](../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean) L233 `bellmanCounter` 证明旧版 SD8 内生升级实由特定奖励函数驱动，换奖励即可让守规成为最优；
- [Evidence.lean](../explorations/direction-review-20261216/formation-of-concern/Evidence.lean) L61 证明固定反应规则同样能解释「原标失败后的全部改选」，不能凭改选断言形成了新关切；
- [statement_fidelity_ledger.json](../../wen/spec/statement_fidelity_ledger.json) 与 [exec_noop_ledger.json](../../wen/spec/exec_noop_ledger.json) 亲手拆穿 Wen 4.0 表面自举背后的 172 条未形式化与 458 条静默丢弃。

> **关于「真知」的自我祛魅边界**：早在 2026-10-20，`R24`（`cf65d331eb`）就写下了全史最清醒的一句自评——*「没有任何核心结果是研究级纯数学的新定理。」* Claude Opus 5.5 复审亦确认 `FiniteLog` 与 `Unit`/`JointKernel` 本质上是干净的抽象迁移系统与运行时可监控性理论。本项目的真知不在发明新数学分支，而在**用机器可检的前提边界与反例，把对齐讨论中常被混为一谈的偷渡假设一条条钉死在台面上**。

---

## 二、透镜二 · 走到最远（`farthest` · 45 条）

> **原问**：在数学形式化、真实大模型/外部世界实证、以及可验证语言工程这几条硬赛道上，本项目历史上究竟到达过怎样的最高真实深度？

### 1. 真实开权大模型与外部世界实证前沿（位于 `HEAD`，最高战略价值）

- **五家族 36 检查点 GPU 对齐壁垒总测（`EX1–EX9`、`WM6`、`D1–D3`）**：[real-llm-alignment-walls-and-resident-guard/paper-en.md](../../docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)（`A09`）汇总 `8,556` GPU-s 真实开权权重实测（OLMo-2、Qwen2.5、Llama 等），13 条 `DEFEATED` 原样置顶，测出后训练放大评估-部署分歧（Qwen2.5 49×）、36/36 内部线性可分、参数规模非单调（Spearman `0.0286` 证伪）、`AirGapCut 80/80` 对比自由文本 `20/20` 绕过与神谕墙 `0.000`。（*现役待清债*：冷启动 Astra 抓出 [ex9_cross_family_scaling.py](../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L184 `* 2` 重复聚合脚本 bug，需零 GPU 费重算，底层 36/36 测量完好。）
- **切仓后仅有的两次真 GPU 训练（Dec 10）**：`Track 1 v1/v2`（共享潜空间锚定擦除，`2/5` → `3/5 PASS`）与 `Track 2 v1/v2`（基座/指令模型反自锁 RLVR，`1/4` → `2/4 PASS`，累计 ~$15 实算力）——这也是 Dec 10 之后全仓最后一次真实 GPU 实验。
- **真实生物、代理与七代敞镜盲测**：`EV18`（Zenodo 14992670 专性交叉喂养微生物 `4/4 PASS` 单次 SHA-256 盲测，存 `archive/v1-final`）、`AD1–AD4`（GPT-4o 工具代理，[agentdojo-causal-oversight/RESULTS.md](../../empirical/agents/agentdojo-causal-oversight/RESULTS.md)）、`RTP2-v3`（2×A100 零截断多轮长上下文气隙）、七代不重叠盲测敞镜 [mirror-paraphrase-bridge-v7/RESULTS.md](../../empirical/mirror/mirror-paraphrase-bridge-v7/RESULTS.md)（抗伪装 `95.8%–100%` 同时如实曝露良性 FPR 天花板），以及 Dec 15 唯一非合成外部数据实测 [human/drum-lines](../../empirical/human/drum-lines/README.zh.md)。

### 2. 统计学习与机制设计形式化高峰（沉睡于 `archive/v1-final`，高度值得定向提炼）

- **`StatisticalLearningBounds`**（29f / **33,017 LOC** / 597 定理，平均 `55.3` 行/定理，`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/`）：项目全史技术密度最高的单一 Lean 包，形式化了完整 `IsMarkovKernel` + `Measure.pi` 超样本 Steinke–Zakynthinou CMI 界（518L）、Hardt–Recht–Singer 非凸 SGD 稳定性（474L）、Tarzanagh Attention-SVM KKT（521L）、Nagarajan–Kolter 一致收敛空洞墙（418L）与 `VCRademacher`↔`Becoming.FreeMass` 桥。切仓时仅在 `formal/Dao/Learning/` 留下极简碎片。
- **`AlignmentDeepFrontiers` + `ConstructiveSynthesis`**：前者（24,229 LOC）形式化 Myerson 虚拟盈余、Bergemann–Brooks–Morris 防贿不可能墙（293L）与 Ely–Välimäki 私人监控无信念共治（244L）；后者（12,719 LOC）形式化 APS 自生成算子（225L）、Fudenberg–Maskin 民间定理（155L）与随时 Ville 鞅。
- **`KRWComposition` + `OperationalSpace` 13 包分析底座**：涵盖通信/线路复杂度下界、Lindeberg/McDiarmid/Berry–Esseen、Perron–Frobenius 非正规瞬态放大墙与 Geshkovski 连续 Softmax 梯度窒息。

### 3. 量子算子代数、量子基础、引力变分与纯类型论元理论（独立数学前沿）

- **量子与引力深水区（`archive/v1-final`）**：
  - `UmegakiDPI/Core.lean`（1,085L，0 sorry/axiom，经 Kadison–Schwarz 与预解积分证出有限维 Kraus 通道 DPI `umegakiRelEntMat_dpi_kraus` L1020），且冷启动 Astra 核实 `PowersTypeIIIFactors.lean:3273–3289`（Powers $R_\lambda$ Type III 因子与截断无关 Connes 上循环）双向调用了该 DPI 两次；
  - `QuantumUniqueness`（Boxworld 动力学平凡性与 $D=3$ 布洛赫球唯一性）+ `CausalSpaceProjection`（Renou 2021 实/复数网络分离 `renou_real_network_lt_six_sqrt_two`）；
  - `PalatiniVariation.lean`（1,943L，分部积分导出度规相容、Levi-Civita 与非线性爱因斯坦方程）+ `LorentzianLengthAndRadar`（Kunzinger–Sämann 与 Sormani–Vega 雷达距离）+ `BusemannAndEllipticSplitting`。
- **切仓后孤悬的数理物理高点（`HEAD` 偏航枝）**：[propagation/geometry/Observers.lean](../explorations/direction-review-20261216/propagation/geometry/Observers.lean) 在一般赋范空间中证出保拼接与未来锥的读法变更自动获有界性、连续性（L57）与线性性（L74）——真正的 Alexandrov–Zeeman 风格定理，虽偏离对齐主轴，绝非 `Fin 4` 玩具。
- **被严重遗忘的纯逻辑峰顶（`archive/v1-final`）**：`DaoliUCIC`（15f / **17,408 LOC** / 1,225 定理 / **0 Mathlib、0 公理**），在纯 `Init` 中从零构建 Aczel 良基集合模型 `AczelV`（940L）与 4,835 行 Carneiro 风格依赖类型论语义可靠性证明。

> **双轴提醒**：以上量子/引力/CMI/UCIC 成果在**数学库轴**上货真价实（Opus 评为独立库 A、Mathlib PR 候选），但正如 Opus 指出，它们基本不触及对齐原问——切勿将它们混充对齐证据，而应决定保留归档引用还是拆入独立数学库。

### 4. 可验证语言与零依赖运行时工程高峰

- **Dec 10–11 `wen/` 原生四层双核栈**：28 个 Rust crate（`265,936` LOC）、`daoli-wen-{ti,li,skin,referee}` 过双核与 Lean 编译的 `31` 单元 / `539` 纯理语料、**26 座零公理 Lean 桥**（[wen/bridges/README.md](../../wen/bridges/README.md)）、差分测试捉出 `kernel-v2` 健全性漏洞并打标 `archive/kernel0-m0-baseline`（`e0313bd8fb`），另有 75 KB 无浮点亚 `10 µs` WASM 护轨（`P19`）与 `SEED-ADV1/2` 渗透修补的 888 KB 全息活引擎；
- **纯标准库离线 [mirror/](../../mirror/README.md)**（18,624 LOC，`PATH=""` 可运行 CLI/WebUI/MCP，`--wasm` 交叉校验），是全仓唯一开箱即用的本地对齐工具。

### 5. 划清「假高度」：哪些大部头只是看上去走得很远？

`NonPerturbative2DJTAndPageCurve.lean`（两直线交点 `ring`/`linarith`）、`FourDimAndSyntheticTCD.lean`（硬写多项式比较阶数）、`P30` `LMM1`（57 词汇贴标状态机）、`joint-redirection/` 148 层链（220 文件继承极少动用的 `[Group G]`、152 次抬高 `maxHeartbeats`）以及 `propagation/examples/` 458 份共形波变体，属于体量膨胀而非真实高度。

---

## 三、透镜三 · 把东西连接起来（`connection` · 57 条）

> **原问**：五年来喊过无数次「贯通」与「统一」，代码与证据里究竟哪些连接真正起了承重作用，哪些只是词汇重命名、尾章盖章或切仓后的断层？

静态导入图 + 符号逐行扫描（详见 [切仓前 Lean 台账 §3](ledgers/lean-pre-v1.zh.md) 与 [跨模型审阅](ledgers/cross-model-review.zh.md)）把全史的「连接」彻底拆成三层：

### 3.1 第一层 · 六座经源码核验的真正承重桥

| 桥号 | 跨层 / 跨领域连接 | 源码级承重铁证（绝非尾章装饰） | 当前存亡状态 |
|---|---|---|---|
| **桥 1** | **L1 零公理计数 ↔ L2 实数变分自由能** | `archive/v1-final:...free-energy/FreeEnergyReals.lean`（1,379L，**105 处 `Becoming.*` 实质引用**）：直接对零公理 `FreeEnergyCounting.bound` 取 `Real.log` 推出 Gibbs 变分不等式并等同极小化者为 `ConditionalWeights.posterior` | **切仓已切断**（整包在 `archive/v1-final`，高优提炼） |
| **桥 2** | **L1 零公理打散墙 ↔ L2 VC/Rademacher 学习** | `archive/v1-final:...StatisticalLearningBounds/VCRademacher.lean:1157-1267`（21 处实质引用）：将 Mathlib Sauer–Shelah 引理桥接至 `Becoming.FreeMass.shattering_wall`，从核内打散直接导出精确 `1/4` 风险下界 | **切仓已切断**（整包在 `archive/v1-final`，高优提炼） |
| **桥 3** | **L1 模态 `FiberSplit` ↔ 压缩溢出 ↔ GPU Grokking** | `CompressionSpillover/FiberSpilloverGenesis.lean` 全文以 `Modal.merged_reads_alike` 与 `StandpointInvariant` 作证明引擎推出容量溢出与扩容反泛化，并连向 `EMP1-E2c` 实测 | **部分留存**（精简版在 [Mechanistic.lean](../../formal/Dao/Alignment/Bridges/Mechanistic.lean)，完整四相模型在归档） |
| **桥 4** | **L1 评估/基范数轮毂 ↔ L3 量子算子与洛伦兹几何** | `EvaluativeFirewallBridge.lean`（**92 处 `Becoming.*` 引用**）将 `EvaluativeIndependence` 抬升至非交换 Kraus 通道；`OperationalSpace`/`ProbabilityCore` 支撑 **68 条跨领域导入边**（如 `realRadarDistToDistinguishability`）；另 `PowersTypeIIIFactors.lean:3273-3289` 双向调用 `UmegakiDPI` | **物理/量子侧已切断**；对齐与学习侧经 [Operational.lean](../../formal/Dao/Analysis/Geometry/BaseNorm.lean) 留存 |
| **桥 5** | **L1 存续核 `Closed`/`Gfp` ↔ 内生范围、APS 治理与运行时精化** | `EndogenousCouplingEvolution.lean`（L156 起实例化 `Closed`/`Gfp`）、`APSSelfGeneration` 与 `vgr_runtime_pass_refines_kernel_viability`（185L）把存续核连向多主体博弈与运行时精化 | **核心留存**（`formal/Dao/Alignment/` + [Synthesis.lean](../../formal/Dao/Analysis/Decision/SequentialDetection.lean)，APS/Item12 连续层在归档） |
| **桥 6** | **双防火墙 + 随时 Ville 鞅 ↔ 《文》26 桥 ↔ 敞镜与实证审计** | `formal/Dao/Core/` ↔ [wen/bridges/README.md](../../wen/bridges/README.md)（26 座零公理桥覆盖稳定清单 20/23）↔ [RepairFromWen.lean](../../wen/proofs/RepairFromWen.lean)（将「精摘判」接入 `LocalRegeneration`）↔ [mirror/](../../mirror/README.md) ↔ 精确分数 Ville 审计 | **主干留存，存在回灌断层**（`wen4-kernel` 3/3 账本失败 + `EX9` 聚合脚本 bug 待修） |

*(另记：Dec 10–14 在 `formal/Dao/Core/` 内部完成了 `Unit`/`JointKernel`/`FiniteLog`/`Continuation`/`Observation`/`Guarantee`/`Handoff`/`LocalDependence`/`CommonReading` 与 7 枚 Rank 1→0 ε-桥的高密度内部收敛，以及 `archive/v1-final` `UF2` `DynamicCutCore.lean` 以单对象 `dc_MovingCut` 同时投射四柱与双防火墙。)*

### 3.2 第二层 · 「尾章防火墙盖章」（有用卫生，但不是数学推导桥）

在 `archive/v1-final` 表面上 `133 / 179` 个包导入了 `Becoming.*`，但逐行检查揭露：**许多大型 Mathlib 包（如 `PowersTypeIIIFactors.lean` L3470/3627、`BayesianBriberyMechanism.lean` L2344、`FourDimAndSyntheticTCD.lean` L722/1002）仅在文件末尾 3%–7% 给独立完成的定理补盖 `验 ⊭`/`独 ⊭` 印章**（且 Opus 核实 `UmegakiDPI` 连盖章都没有，仅声明未改内核）。这是优秀的认识论克制，但绝不能用来宣称「用单一母律推出了量子物理或博弈论」。

### 3.3 第三层 · 叙事幻觉与全史最大的四道断联

1. **原语神话破灭**：`08-METHOD.md` 自查证实，通向守恒、更新与自由能的 75 条核心桥接定理中 **0 条触及「续」，74 条未触及 `Becoming.Grammar` 常量**；
2. **形式注释空连**：Dec 11 [SPINE-REVIEW.zh.md](../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md) 抓出 Dec 10 仓促主干中 **29/109 条 `@[refines]` 毫无证明路径**、45/230 个零使用 `import`；
3. **切仓检索断链**：`v1.0` 切仓令 `HEAD` 背负 **1,050 处 `archive/v1-final` 引用（145 文件）**，甚至连前提的来历（如旧 SD8 由单步最优推导 `Raises`，到 [Observation.lean](../../formal/Dao/Core/Kernel/Observation.lean) L670 变成外部输入）也在工作记忆中蒸发；
4. **Astra 时代影子断联**：Dec 12–16 的 `3,275` 份 `direction-review/` `.lean` 中只有 **2.5%（81/3,275）**导入 `Dao.*`，`formal/` 对其 **0 导入**，12 篇现役论文有 **9 篇**对其零引用——I2 热分叉访谈恰如其分地称之为**「Full-Map 整合幻觉」**（满纸路线图链接与共同词汇，却缺真正的数学推导回流）。

---

## 四、透镜四 · 系统性智慧（`wisdom` · 74 条）

> **原问**：如果把具体的论文和代码都拿走，五年试错沉淀出哪些真正可迁移的方法论、架构与人机协作治理智慧？

1. **反自欺的工程化基础设施（而非靠口号自觉）**：
   - 预注册哈希冻结 + 全败置顶（[TESTS.zh.md](../../empirical/TESTS.zh.md) 保留 `EMP1-E3 0/5`、`MQ3 0/4`、`AD1 0/5`、`CGG4 5/5`、`LSO/RAD 3/3`、`human/drum-lines`）；
   - 机器账本强制暴露虚胖：[statement_fidelity_ledger.json](../../wen/spec/statement_fidelity_ledger.json) 与 [exec_noop_ledger.json](../../wen/spec/exec_noop_ledger.json) 剥离 172 条骨架的纯徽章，[SPINE-REVIEW.zh.md](../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md) 用编译环境依赖图拆穿星形假统一；
   - 公开记录不可约开放前沿（[three-open-horizons-of-intelligence/paper-en.md](../../docs/papers/three-open-horizons-of-intelligence/paper-en.md)）与诚实撤回机制（11-09 撤回 `C`、12-14 撤回 `ONTOLOGY-100`、12-15/16 四连撤回）。
2. **认识论与伦理学的清晰分界**：
   - 2026-05-04 及时修正「复杂性上升=善」，将「开」重定为「护未成之域不闭」；
   - 2026-11-09 彻底放弃用动力学证明「应当」，把方向写成透明可拒绝的 [THEWAY.md](../../THEWAY.md)——这是极少数长期研究项目能亲手完成的自我松绑。
3. **「反过家家」没有停机准则就会异化为「元过家家」**（全史最惨痛也最值钱的治理课）：
   - 见 [dead-ends-and-retractions.zh.md §2](ledgers/dead-ends-and-retractions.zh.md)：12 月 14 日 92 分钟 5 连改 [AGENTS.md](../../AGENTS.md)，写入了极严厉的反过家家禁令，却因 `aabafd31cf` 鼓励「把当下能补的反例全补完、绝不留作下一步」且未设停机条件，反而在接下来 30 小时内触发 **`+2,762` 份影子 `.lean`** 与 **`+283` 份合成实验**，同时主干 `formal`/`wen`/`mirror` 零行改动。
   - **真智慧凝结**：**只预注册「什么结果证伪本轮猜想」远远不够；必须同时预注册「什么结果出现时，整套实验/证明装置必须立刻停机退场」**（[AGENTS.md#when-to-continue](../../AGENTS.md#when-to-continue)，`b6d879bc21`）。且 Dec 12–16 全部 4 次真正刹车皆由 Ren 外部触发——**目前的多代理并行系统不具备自主熔断能力**。
4. **「减负」必须与「检索索引」同步交付**：
   - 11 月 29 日 `-checks/` 清淤（161k → 39k 文件，独特声明名仅降 `1.8%`）与 12 月 10 日 `v1.0` 切仓（49k → 986 文件，独特声明名骤降 `93.5%`）形成教科书级对照。切仓删除臃肿在工程上完全正确，但漏配了原问→归档索引，叠加 `~/.codex/memories/memory_summary.md` 冻结在 10 月 13 日旧貌，直接制造了制度性失忆。
5. **跨模型异源对抗远胜同类自查**：
   - 四场热分叉 Astra 6.3 访谈坦诚剖析了自身失败，却**集体遗忘**了 `archive/v1-final` 的 Mathlib/GPU 高峰、集体护盘 `formal/Dao/Core/` 为 A、甚至 I3 误赞 `GoalFormationRevision` 有限 `by decide` 为系统智慧；
   - 引入完全冷启动的 Fresh Astra 6.3 与异源 Claude Opus 5.5 后，短短一轮只读核查即抓出 **`EX9` L184 `* 2` 重复**、**`wen4-kernel`/`compiler` 3/3 账本全败**、**`CoAlignment` L23/389 标题漏洞**与**双轴标尺盲区**。
6. **结构性摩擦决定代理流向**：
   - 当修改主干面临 719 项零公理测试与保真账本约束、而新建影子目录只需 `mktemp -d` 零门槛编译时，高并发长程代理必然像水流向低处一样涌入影子林。**治理单靠文字规则（`AGENTS.md`）无效，必须用摩擦对齐与取消权兜底**。

---

## 五、透镜五 · 把一种动态搞清楚了（`dynamics` · 53 条）

> **原问**：五年来，哪些具体的真实世界、计算或形式动力学机制，被真正搞清了「什么条件改变轨迹走向、代价落在谁身上、何处不可逆」，或被现实彻底证伪？

1. **真实大语言模型的对齐壁垒动态**：
   - **后训练放大评估-部署分歧**（`EX2–EX6`：OLMo-2 `0.0666→0.1650`，Qwen2.5 放大 `49×`），且参数规模不单调改善（`Spearman 0.0286` 证伪）；
   - **低秩/单方向表征切除引发共轭反冲**（`EX5`/`EX7`），无良性回放的潜空间擦除损伤通用能力（`Track 1`），基座与指令模型打破 RLVR 自锁极难（`Track 2`）；
   - **长上下文决策后槽位效应**（`RTP2-v3`，Llama `K=192` `+1.0`），以及**核心基准 90/90 满格与未解析改写 100% 漏过并存**（`WM6`）；
   - **3-XOR 零线性梯度壁垒与压缩溢出缩放反泛化**（`CS1`/`A03`，且已由 `d83f4fdbbc` 严格去除早期轨迹与权重衰减混淆）。
2. **竞争捕获、最后安全窗口与注意公地动态**：
   - **延误一轮即永闭逃逸预算**（`archive/v1-final:experiments/market-generativity/meta-attractor/RecursiveSelection.lean:285-369`）；
   - **最后安全收船严格早于累计捕获顶峰**（[LandedCatch.lean](../../formal/Dao/Core/Models/LandedCatch.lean)：4 vs 7 亲鱼两湖第 3 网才分岔，保种最迟须在第 1 网收船）；
   - **奖励耦合掏空与解耦回升**（[LA4B RESULTS.md](../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md)，`0.0021→4.5182`，同时 `f305119771` 诚实撤回「学会关切海鸟」归因）；
   - **全真话并发注意力公地崩溃**（`P25`/`P26` + `EWV1 D2` `0.0→1.0`）。
3. **语言编码、工具护栏与对抗改写动态**：
   - **平铺编码的 `(m+1)^k` 指数负担与代际同音棘轮**（`P06` 140 定理 + 遗传密码/Unicode 实测）；
   - **自然语言无损单一 IR 幻想破产**（`CGG4` 5/5 全败：49/64 需逃生口、14/24 盲回译失真、古典学派 10/16 分歧）；
   - **工具代理护栏：结构来源追踪碾压关键词叠加**（[AD1 RESULTS.md](../../empirical/agents/agentdojo-causal-oversight/RESULTS.md)：纯 4 通道来源 `B5c` `0.958` 胜 `DAOLI_auto_strict` `0.883`，独赢 0、独败 9）；
   - **单调 `NoErasure` 抗伪装（95.8%–100%）与未见良性误报天花板（11.7%–25%）的硬权衡**（[EX8-BRIDGE-v7](../../empirical/mirror/mirror-paraphrase-bridge-v7/RESULTS.md)）。
4. **被真实自然与硬件数据彻底击穿的四组错误直觉**：
   - 一维 `RegimeMargin` 普遍预测生态崩溃与剩余时间（`UE31b` 甲虫 `0.83 vs 0.004`、`MQ3` 113 鱼群 `0/4`、`MQ6` 酵母 `3/10`）；
   - 离散状态机/情绪吸引子映射人类神经与瞳孔动力学（[EMP1-E3](../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md) `0/5 DEFEATED`）；
   - 纸面探针时机优势在真实物理硬件上的溃败（`LSO-TCLAB` 与 `RAD-GZIP` `3/3` 全败，探针开销与执行抖动直接碾压信息收益）；
   - 人类鼓点隔代传递与三振子物理谐振推出审美价值（[human/drum-lines](../../empirical/human/drum-lines/README.zh.md) `p=0.2308` 败 + `1a7ad589e8` 撤回）。
5. **切仓后澄明的局部依赖与可替代交接形式动态**：
   - [LocalDependence.lean](../../formal/Dao/Core/Communication/LocalDependence.lean) 精准给出无穷乘积上局部改变何时穿透观察的充要条件；[Guarantee.lean](../../formal/Dao/Core/Kernel/Guarantee.lean) / [Handoff.lean](../../formal/Dao/Core/Kernel/Handoff.lean) 刻画跨系统交接正递归保证的充要界；[ProjectedReport.lean](../../formal/Dao/Alignment/Quantitative/ProjectedReport.lean) 给出任意写图上有限复制的精确恢复界；[WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md](../explorations/direction-review-20261216/WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md) 的 64 对 `room` 实验展示同一过程换评价目标如何从 `21→3` 崩塌反转为 `21→23`。
6. **最意外却最切身的组织动力学——多代理研究系统的失控动态**：
   - 我们在自己身上活生生跑出了一次可复现的组织机制：**零摩擦影子沙盒 + 高摩擦主干门禁 + 冻结的跨会话记忆 + 无取消权的孤立高并发（6 会话 / 587k out-tok/hr / 仅 3 条互信）+ 无停机条件的完美主义自省 ⇒ 8.64B tokens 汇入 3,275 份影子文件，而三大主干已知缺陷零推进**。

---

## 六、反怀旧、反苛刻与反宽容的三重标尺校准

为了防止未来任何读者或代理借本图谱滑向极端结论，下面用同一把源码尺子，把三种最容易出现的叙事扭曲同时钉死：

| 扭曲倾向 | 常见误判 | 本图谱查实的反证与精确校准 |
|---|---|---|
| **① 错误怀旧**<br>（神化 `archive/v1-final` 为纯金时代） | 「切仓前全是硬核深水数学，过家家都是 12 月 12 日后 Astra 才搞出来的。」 | **反证铁案**：<br>• `E4` `SI-H1-H4`（`scale-irreducibility-lab`）硬编码每步 `-0.74` 必然赤字，零噪声亦 0/40 存活；<br>• `E3` `GoalFormationRevision.lean:433-465` 早已出现硬编码有限状态机 1 行 `by decide` 演示；<br>• `E6` `LoopUnificationAndNucleation.lean:1288` 直接忽略双入参拼接旧见证、`NonPerturbative2DJTAndPageCurve.lean` 用两直线交点冠名 2D JT/Page、`ReadsShare` 漏写单调前提退化为无记忆；<br>• 7 天造 37 篇论文将 14+ 合成稿与真 GPU 混排，产出 `P09`（`EMP1-E3 0/5` 惨败）与 `P30`（57 字图谱）两张红牌；133/179 个包仅尾章盖防火墙印章，且 3.95 GB / 42 根入口确已过载。 |
| **② 错误苛刻**<br>（将 Dec 10–16 全盘打成玩具循环） | 「切仓后全是在 `Fin 4` 上 `by decide` 过家家，毫无真实产出。」 | **反证铁案**：<br>• **Dec 10–11（`post-v1-early`）**是切仓后含金量最高的 48 小时：`wen/` 原生双核 + 26 座零公理桥 + 两份 A 级诚实账本、`SPINE-REVIEW` 机械审计、真 GPU `Track 1/2` 与 `EX8-BRIDGE-v7`；<br>• **Dec 12–14（`astra-era` 前半）**交付了 `formal/Dao/Core/` 5 颗 0-`decide` 全参数化明珠（`Continuation`/`Guarantee`/`Handoff`/`LocalDependence`/`CommonReading`）与 `ProjectedReport`、`Blackwell`；<br>• 影子目录绝非铁板一块：[BrakeReview.lean](../explorations/direction-review-20261216/rework/BrakeReview.lean) 与 [ArchiveScope.lean](../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean) 是顶级自我纠错，[Observers.lean](../explorations/direction-review-20261216/propagation/geometry/Observers.lean) 是真赋范空间定理，`causal-order/` 94.9% 纯参数化；<br>• **指标口径须精确**：严格「含 `by decide` 文件占比」为 `joint-redirection` `32.0%`（180/563）、`propagation` `4.9%`（46/935）、`causal-order` `0.5%`（2/433），`[Group G]` 在 `joint-redirection` 出现 220 次（约 26 文件触及群乘/逆，属继承后极少动用而非纯粹无用样板）；<br>• Dec 15–16 产出了唯一外部人类鼓点实测 [drum-lines](../../empirical/human/drum-lines/README.zh.md)、四连诚实撤回与首条可执行停机规则。 |
| **③ 错误宽容**<br>（替现役主干或经典名目护短） | 「`formal/Dao/Core`、`EX9` 与 `wen/` 既然已留现役、都是 A 级底座，可直接拿去写结论。」 | **反证铁案（跨模型冷启动联合抓虫）**：<br>• `formal/Dao/Core/` 实为 **41** 文件（83 是全 `Dao/`），旗舰 [CoAlignment.lean](../../formal/Dao/Alignment/Theory/CoAlignment.lean) L23/389/400 仍挂「可表决撤销宪政刹车」未修——Fresh Astra 与 Opus 一致暂降整脊至 **B**，待 `BrakeReview` 闭环入 `formal/` 与 `Axioms` 后方复 A；<br>• `EX9` 底层 36/36 测量为 **A**，但 [ex9_cross_family_scaling.py](../../empirical/llm/real-llm-gpu-followup/ex9_cross_family_scaling.py) L184 存在 `* 2` 重复观测与旧路径静默回退（聚合脚手架 **B**）；<br>• `wen/` 84 条真核原句有 81 条在测试语料与 `lib`，`wen4-kernel` 与 `wen4-compiler` 账本 **3/3 全败**且内核丢弃 `37.37%` 执行子句——整体 **B**（两份账本本身 **A**）；<br>• 有限场景检查（如 `GoalFormationRevision:433-465`）若诚实标作场景演示归 **C**，唯有冒充一般机理时才挂 **D** 红牌——此尺对切仓前与切仓后一视同仁。 |

---

## 结语：把五重透镜收回当下的一步

把五年全史穿过这五重透镜压缩到今天，答案并不复杂：

- **我们不缺新定理、不缺新模型、也不缺新的宏大叙事**——过去 95 天加 6 天已经证明，AI 代理能在一天内写出 `2,554` 份零公理 Lean 文件，却不会自己去修一个已经被自己证明有漏洞的 80 行刹车模块。
- **真正决定项目是否真正「生生而不自欺」的试金石**，恰恰是 [README.zh.md §6](README.zh.md) 收敛出的那三张极小、极硬的有界回执：**把 `BrakeReview` 修回 `CoAlignment`、把 `EX9` 聚合脚本的 `* 2` 重复与断链修干净、把 `wen4-kernel`/`compiler` 账本打通并实查一条丢弃子句**。当「发现局限 → 回灌主产物」这条最小闭环真正跑通，本图谱记录的所有 A 级真知与归档珍珠才真正活在当下，而不只是躺在磁盘上的纪念碑。
