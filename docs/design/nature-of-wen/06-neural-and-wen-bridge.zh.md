# 「文」的计算与神经落地：隐流形几何变换、活《文》内核与双轨桥接架构对比

> **定位：** 回答 [`README.zh.md`](./README.zh.md) 中「1D 串行算子流驱动高维境拓扑变化」如何落地到两类真实计算基底——**（1）现代 Transformer / LLM 的连续隐流形变换**，与**（2）本仓 `《文》` + `mirror/` 形式可核查系统**——并对比四套连接流动串行语言与形式内核的具体架构及其失效模式。  
> **红牌自检（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)、[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)）：**  
> - **拒绝文言本质主义（`DE-23`）：** 文言文没有任何超越其他自然语言或形式语言的逻辑/信息论特权。它之所以被用作诊断样本，仅因剥除了形态屈折与显式括号，把「1D 串行流如何驱动高维语境形变」与「伪装理解的模板/静默跳过如何立即崩盘」裸露得最直接。`《文》` 的可靠性只能来自形式核验与显式桥接，不来自古汉语修辞。  
> - **不把工程隐喻当证明：** 本文严格区分四类认识论标签：**`[已证/仓库现有]`**（`formal/Dao/` 或 `wen/` 已机器核验的定理或构造，明确区分 0 公理 `Init`-only 与 Mathlib 3 公理）、**`[构造/推演]`**（基于现有定理对全尺寸 LLM 或 `ONE-WEN` 目标态的结构映射，非机械等价证明）、**`[实证锚点]`**（仓内已运行账本、GPU/本地基准实测结果）与 **`[反例/未定]`**（已被实证击穿的假说、当前公开失败项或尚未闭环的边界）。

---

## 一、Transformer / LLM 如何将 1D 串行 Token 流实现为隐流形几何变换

先把最危险的修辞通胀压掉：**Transformer 的前向传播不是 Lean 类型检查，注意力权重也不是无误差的代数证明。** 但正如 [`paper-zh.md`](../../papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md) 与 [`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean) 所揭示的，任何受限有限基底想用 1D 串行输入处理高维可组合结构，都会撞上同一组信息几何壁垒，从而在结构上呈现出清晰的对应与硬分叉。

### 1.1 四重对应机制：`CompiledToken`、残差「境」、多头路由与外置 CoT

| 计算组件（Transformer / LLM） | 在「文」动力学中的角色 | 仓内形式锚点 `[已证/仓库现有]` | 真实对应界限与反例 `[实证锚点]` / `[反例/未定]` |
|---|---|---|---|
| **词表嵌入 $E[w_t] \in \mathbb{R}^d$** | **预编译压缩指针（`CompiledToken`）：** 把高频共现的多维切片压成单位查询代价的离散指针，在激活时拉动局部子空间 | [`AttentionAndCompression.lean#L308-L365`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308-L365)（`CompiledToken`、`compressionPreservesExactFocusAtUnitCost`、`focusEmergesAtIntersection`、`pigeonholeForcesLossyCompression`）`[0-axiom]`；[`SuperpositionAndLoRA.lean#L165`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean#L165)（`residualWelchFrameInterference`）`[Mathlib]` | 维度 $d \ll M$ 概念数，信息必然挤在近似正交叠加态里受 Welch 干扰下界限制；[`DE-19`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L117) 证留出集 `352/352` 在保答案互换干预下跌至 `0/96`，说明表象拟合不等于习得代数不变式 |
| **残差总线 $x_t^{(0)} \to \cdots \to x_t^{(L)}$ + Pre-RMSNorm** | **随算子流演化的「境」载体与尺度收口：** 每层仅向共享总线读写增量 $\Delta x$，Pre-RMSNorm 把输入锁回可控球面，防下溢消散也防同向爆表 | [`RelationalGenesis.lean#L373`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L373)（`pureChainDrainsVsResidualBusPreserves`）与 [`L497`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L497)（`unboundedResidualExplosionWall`）`[0-axiom]`；[`ResidualAndNorm.lean#L68`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean#L68)（`preRmsNormSphereInvariance`、`multilayerRmsNormEnvelope`）`[Mathlib]` | **`[反例/未定]`** 残差流里的可线性读出方向（如线性探针）**不等于**可控行为改向：[`EMP1-E1`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L129)（`DE-22`）`4/8` 失败；[`EX5`/`EX7`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L133)（`DE-26`）证低秩线性切除诱发共轭反冲，`WM6` 核心题 `90/90` 仍 `100%` 漏过未解析改写 |
| **多头自注意力（Multi-Head Q–K–V）** | **动态切面路由、正交交叉聚焦与在线梯度步骤：** 依据当前上下文动态粘合跨位置依赖（模拟无标点流里的「覆盖粘合」与零回指追踪），多头并行持守正交切面避免单头混叠 | [`RelationalGenesis.lean#L590`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L590)（`fixedTopologyFiberSplitVsDynamicGluing`）与 [`L649`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L649)（`singleHeadCrossedObstructionVsMultihead`）`[0-axiom]`；[`AttentionAndICL.lean#L550`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L550)（`twoLayerInductionCopyHead`）与 [`L891`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L891)（`linearAttentionEqOneStepGd`）`[Mathlib]` | **双侧退化壁 `[已证/仓库现有]`：** 无残差时有界 logits 的 softmax 依 Dobrushin 系数指数坍缩为秩 1 均值（[`softmaxDobrushinRankCollapse`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L1001)）；逆温 $\beta$ 过高又把梯度指数窒息（[`highBetaSoftmaxGradientSuffocation`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean#L384)）。此外，线性注意力等价于从 $0$ 出发做一步平方风险 GD，仅在可加/可组合邻域内有效 |
| **宽深 MLP 升维 + 外部 CoT（Scratchpad）** | **非线性切分与把深度摊回 1D 串行流：** MLP 先窄扩宽再用非线性门控摊平高阶异或（如 `3-XOR`）；CoT 把隐态写回 1D token 流突破固定前向深度 $D$ 的 $2^D$ 扇入上限 | [`RelationalGenesis.lean#L758`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean#L758)（`linearTransportBlindToParityVsExpandCut`）`[0-axiom]`；[`AdaptiveHorizons.lean#L1007`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1007)（`boundedDepthDagParityWall`）与 [`L1190`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1190)（`externalizedScratchpadLiftsFixedDepth`）`[0-axiom]` | **`[实证锚点]`** `parity-order-reduction-lab` 端到端 MLP `0.5930` vs CoT `0.9954`（`12/12`）。**`[反例/未定]`** 真实深网里 `EX3-H1`（0.5B–32B 幂律标度假说，`ρ=0.028571` 否决）与 `EX4-H1`（SNR `<1.25` 否决）及 `E2b_H1`（`3-XOR` `0.6683 < 0.85` 否决）表明真实语料/训练动力学与玩具模型存在鸿沟 |

### 1.2 神经网络与「文」的两道硬分叉（为何不能只靠 LLM 自己完成「文」的承诺）

1. **漂移把合并的两种情形分开时，缓存压缩会自动失明（Automated Inattention）`[已证/仓库现有]`：**  
   [`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L475) 证明：一旦预编译词元 `C.token` 把一组切片 `C.dims` 折叠固化，当真实世界在某条切片 `d ∈ C.dims` 上发生漂移（`FDrift.slice d s₁ ≠ FDrift.slice d s₂`）并劈开生死谓词 `Viable` 时，**只要漂移前观测一致，`C.token s₁ = C.token s₂` 必定成立**——一切依赖冻结解码器 `Code → Bool` 与 `C.token`-闭合证书的判断全部失效。  
   在部署期权重冻结的 LLM 上，这一机制与 [`frozenSlowStateDriftWallVsEmbodiedCoBecoming`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L731) 叠加：哪怕快上下文调度 `sched` 每步做到窗内最优，一旦外部制度漂移越过慢权重容限，宿主储备必归零。`[构造/推演]` 换言之，**LLM 在推理期只能靠注意力重组已有切片（`解字 / decompressionRestoresLostDistinction`），却无法凭单次前向自身生出未曾见过的稳定慢算子（`开维`）。**
2. **有损思维链（Lossy CoT）会直接在 1D 串行流内复现 `FiberSplit` `[已证/仓库现有]`：**  
   虽然 `externalizedScratchpadLiftsFixedDepth` 证明把中间状态外写回 1D 串行流可以绕过固定深度限制，但 [`lossyScratchpadRefutesRecurrence`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean#L1256) 紧接着封死了廉价乐观：**只要落盘到 1D 序列里的草稿摘要 `q : State → ScratchTok` 合并了两个在下一步转移下会分岔的状态（`q s₁ = q s₂` 但 `q (next s₁ a) ≠ q (next s₂ a)`），就构成 `FiberSplit q`，任何依赖该草稿的递推律都不存在。**  
   这正是自然语言 CoT 产生「表面步步自洽、实际中途偷换概念（`CoverSite` 粘合失败）」的精确数学根源：1D 自然语言 token 流的低带宽与商压缩天性，在没有独立核检验器锚定时，会把「顺滑的局部续写」伪装成「守住不变量的讲道理」。

---

## 二、`《文》` 架构如何捕捉活拓扑聚焦与显影缺口，而不堕为假模板或死 DSL

要把上述直觉做成真实可跑的系统，先必须直面仓库里已经被实测台账钉死的两次「堕落」。

### 2.1 两面红牌镜子：假语法模板（`DE-27`）与静默擦除伪自举（`DE-28`）

1. **假语法模板（`DE-27`，[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json)）：** `[实证锚点]`  
   全仓 52 个 `.wen4` 文件中 9 个编译失败；256 条定理证书里**只有 84 条（`checks_the_written_sentence: 84`）真正把纸上原句降成对应核项**，其余 **172 条未形式化**（`148` 条落入 `RelationalSkeleton` 恒真式骨架 + `24` 条走 `template` 形状模板），其中 `wen4-li` 仅 `1/72`、`wen4-meta` 仅 `1/60`、`wen4-seed-spec` 为 `0/23`。正如 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L78-L80) 与 [`elab.rs`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs) 所揭露的：第 6 路看到「模块有三个以上自然数字段记录且文本含『至』和『之映』」就直接调用手写的 `synthesize_retentive_safe_theorem`，陈述正文与证明步骤不决定核内定理；另一条兜底路只扫「若…则」就送进 `P → P`。**表面全绿，实则在用模板演「过家家」。**
2. **静默擦除死 DSL（`DE-28`，[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json)）：** `[实证锚点]`  
   `立运曰` 执行编译器在 16 个文件 219 例程 4,038 条子句中，经 Round 2B 修复后仍有 **368 句（`9.11%`）被静默丢弃**为 `NoOp`/跳过（其中 `wen4-kernel` 高达 **`24.71%` = `194/785`**），另有 **482 次静默回落**（变量/字段读 `0` 等）。更要命的是，[`docs/LOOP.md`](../../LOOP.md#L23) 指明 **`stage1 == stage2 == stage3` 的逐比特自举不动点当时就已经成立，却同时带着超过两成的核子句静默丢失**——这说明「自举跑通 / DSL 语法不报错」绝不等于「语义保真」。

### 2.2 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md) 的解法：既不要模板猜句，也不要闭锁死语法

结合 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md) 与 [`BLUEPRINT.zh.md`](../wen-compression-tree/BLUEPRINT.zh.md)，活 `《文》` 捕捉拓扑聚焦、部分匹配与缺口显影的核心机制在于把**「语法猜测」替换成「带洞类型化境演算 + 见证驱动裁决」**：

1. **单一核对象：`境 Γ ⊢ 路 p ：结论 C`（[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L30-L67)） `[构造/推演]`**  
   - **证、懂、说同源：** 不再维护 6 份各读各的路由器。给定 `{Γ, p, C}` 是「证」；给定 `{p, C}` 从已检核项反推每步实际引用了 `Γ` 中哪些项、删去某项断在何处，是「懂」（重构上下文焦点）；给定 `{Γ}` 在库中匹配所有理的所需境，是「说」。
   - **前置条件入类型，而非旁挂字符串：** 废除 `elab.rs` 里把 `须` 开放算子登记为 `True : True.intro`、把适用条件塞进字符串 `PrecondHeader` 的做法；一切前提、前置条件、模块参数统一成为 `Γ` 中的带类型依赖项。
   - **防止强行合一的底层区分：** 虽然统一为同一判断形式，[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L67) 明确保留**局部前提语境（嵌套即撤）**、**世界演化状态（相继提交）**与**观察窗（商投影）**三者在数据结构上的独立性。
2. **零模板 + 带洞弱理 + 四值带见证裁决（`定 / 缺 / 悖 / 未`） `[构造/推演]`**  
   - **为什么不用假模板也能处理未写全的流动文本？** [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L106-L113) 废除一切 `RelationalSkeleton` 和形状模板，规定：**句子要么经带类型读法真正降成核项，要么降成「`未`（`unmapped_yet`）+ 核仍能检查的带洞弱理（typed hole）」——即『若补齐这几项带类型的洞，则结论成立』。** 这样系统既不会因一丝不完整就变成「一碰就死的刚性 DSL」，也不会用 `P → P` 撒谎。
   - **把「缺口显影」一等化：** 严格区分 `未`（未形式化/搜索未及）与 `缺`（**有核内反例见证的不可判性**）。当 `Γ` 对目标理只对上一部分时，若搜索能在当前境里构造出一对同在观察窗下、结论却一真一假的单元实例（正是 [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) 的 `FiberSplit` / `closedIffNotFiberSplit`），系统就输出带见证的 `缺`——**把隐藏分岔直接端到台面上，而不是选一个看似合理的默认绑定糊弄过去。**
3. **活的拓扑聚焦与「验路—信念—期限」闭环 `[已证/仓库现有]` + `[构造/推演]`**  
   - **无括号零回指的中间路线（不退回过家家）：** 针对文言常见零回指与隐含主语，核外附表（[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L104,L128)）可按类型兼容与显著度给出候选，但**附表本身不被信任**——每个绑定都必须交回核做类型检查；若多个候选均通过类型检查（真歧义），绝不靠启发式硬选一个，而是如实报出并列候选项（或置为 `缺`），把裁决权交给透视图或外部交互。
   - **从 `缺` 长出最粗一问（`验路`）：** 一旦捕获一对 `FiberSplit` 见证，[`openByProbeOfAgreeWitness`](../../../formal/Dao/Core/Kernel/Openness.lean#L801) 与 [`cachedCompressionOpensDimension`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L831) `[0-axiom]` 表明：加上一个可判定探针即在核内生成开维阶段，把分裂愈合为新协调轴。对应的「说」不必全盘审问，只需输出**恰好能劈开该对实例的最粗是非问**（打上 `验` 墙，要求去现实测试）以及距不可逆动作的最晚期限（[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L184-L194)）。
4. **表示无关双射皮肤与逐条内容桥（封死形式漂移） `[已证/仓库现有]`**  
   - [`BLUEPRINT.zh.md`](../wen-compression-tree/BLUEPRINT.zh.md) 的 `Wen-Core`（`539` 条纯 `S1` 定理导出 0 公理 Lean 4，通过 Rust + 零导入 WASM + Lean 4 三核门，经外置 [`skin_map.json`](../../../wen/wen-core/skin_map.json) 纯单语往返逐字节同一）已经证出：**真正承载推理的是 `3+1` μCIC 内核（`K0-SORT / K0-PI / K0-IND / K0-WALL`）与紧凑压缩点 DAG，字面词表只是可置换的双射句柄。**
   - 而在库与 `formal/Dao` 的连接处，[`wen/bridges/README.md`](../../../wen/bridges/README.md) 通过**不引用双方定理证明的逐项等价（`WenHypᵢ ↔ DaoHypᵢ`）+ Guard 传递闭包审计**，机械保证两边核验的是**同一句话**而非同名不同义。

---

## 三、四套「流动串行流 ↔ 形式可核查内核」桥接架构对比与失效解剖

在明确了神经侧的隐流形现实与 `《文》` 侧的带洞核演算后，把本仓与外部常见路线收拢为四套具体架构，特别厘清 **`mirror/` 与 `wen/` 的边界切分**。

### 3.1 结构对比总表

| 架构方案 | 数据流与切分边界 | 仓内/现实原型 | 核心优势 | 致命失效模式（实测或已证） |
|---|---|---|---|---|
| **方案 A：端到端神经/启发式表层直译 + 模板兜底** | 流动文本 $\xrightarrow{\text{LLM/正则/形状匹配}}$ 核项或恒真骨架 | 早期 `wen4-elab` 第 6 路与 `RelationalSkeleton`；纯词面规则审计器 | 上手门槛最低，看似「什么句子都能接、跑起来全绿」 | **1. 形式空壳（`DE-27`）：** 172/256 条非保真，改结论仍绿；<br>**2. 静默擦除（`DE-28`）：** 368/4,038 子句丢弃而自举不动点照常bit-identical；<br>**3. 词法脆性（`MIR-RRI-2 v3`）：** `BenFPR = 9/25 = 0.3600` (`G2 FAIL`), vs `Arm2` `p = 0.122078` (`G3 FAIL`)，被简单词法改写 (`R2-ADV-12/17`) 绕过 |
| **方案 B：强闭环刚性受控 DSL（纯内核直写）** | 抛弃自由文本，人或 LLM 必须按锁定文法手写 `.wenc` / 受控源码 $\to$ `3+1` 内核 | [`Wen-Core`](../wen-compression-tree/BLUEPRINT.zh.md)（`00..04.wenc` 三核门 539 定理）；理想态原生 `wen-ti` 单元 | 可信基极小、0 模板、`S1` 零公理可靠、`skin_map` 表示无关 | **1. 准入壁垒：** 日常工具调用、自然对话与异构语境无法预先全手写成 `.wenc`；<br>**2. 现实前提盲区（`验 ⊭`）：** 内部 100% 健全不担保现实满足前提——如 [`EBS-SNOW-CRAB-V1`](../../LOOP.md#L31) 以 `11.304×` 缺口推翻 `BayTraj.balance`、[`AD1`](../../../empirical/agents/agentdojo-causal-oversight/RESULTS.md) 复杂因果叠加层 `0.883` 败给 `B5c_provenance_only` `0.958`（`0` 独赢 `9` 独败，`DE-24`） |
| **方案 C（仓内现役）：`mirror/`（`S2` 提炼+诚实弃权）× `wen/`（非回声双锁 WASM 核）** | 自由流 $\xrightarrow{\text{Python } \texttt{sketch\_bridge}}$ 原始 `WriteFootprint`（剥去预判标签）$\xrightarrow{\texttt{wen4\_bridge}}$ 双 WASM 独立重算（`stage2` + `daoli_seed`） | [`mirror/sketch_bridge.py`](../../../mirror/legacy/sketch_bridge.py) + [`mirror/wen4_bridge.py`](../../../mirror/wen/wen4_bridge/__init__.py) + [`Refinement.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean) | **成功杀死「自证回声」：** 拒绝篡改裁决（`VERDICT_MISMATCH`），`>50` 槽位 fail-closed；`EX6` 80 例注入与毒化达到 `1.0` 安全效用；`102/102` 护栏测试通过 | **1. 上游提取盲区：** 自然语言 $\to$ `WriteFootprint` 仍在 Python 运行；[`extractorBlindspotRefinementWall`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1127) 证只要提取器合并风险轨迹，下游双核再严也盲（`EX6` 纯语义投毒诚实撞出 `0.50` 边界；`R2-ADV-21` 逃过逐动作检查）；<br>**2. 单核信任墙（`MIR-RRI-2`）：** `9/9` 良性误报源于无法对比自然语言声明与 Lean 定理正文；<br>**3. 运行时到 Lean 精化桥未闭环（[`LOOP.md` L4](../../LOOP.md#L24)）** |
| **方案 D（目标演化态）：`ONE-WEN` 带洞部分辨认 × 神经候选提议 × `FiberSplit` 验路闭环** | LLM/神经模型仅作 `S2` 候选提议器与回指排序器 $\to$ `ONE-WEN` 核输出 **`定 / 缺 / 悖 / 未` + 带洞弱理** $\to$ 遇 `缺` 输出**最粗验路一问 + 期限**回现实取证 $\to$ 必要时 `开维` | [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md) + `Wen-Core` 3 核门 + `wen/bridges/` + `mirror/` 双锁前端 | 兼顾流体与严格性：**神经提案的灵活度 × 内核零模板拒假绿 × 缺口可计算显影 × 真实世界阻尼回流**；用双核检查与陈述还原消除单核误报和模板空壳 | **1. 歧义爆炸风险（[`ONE-WEN.zh.md#L298`](../wen-unification/ONE-WEN.zh.md#L298)）：** 真实无括号文本零回指极其密集，若严格把并列回指全报 `缺`，可能令多数地道句子卡死；若放宽，则滑回启发式 `过家家`；<br>**2. 载体不可判定：** 多数高阶理上搜不出具体分裂见证只能落入 `未`，使「说」的分裂搜索覆盖变窄；<br>**3. 仍受 `验 ⊭` 限制** |

### 3.2 `mirror/` 与 `wen/` 的精确结构分界（避免职责错位）

综合 [`mirror/README.md`](../../../mirror/README.md)、[`wen/web/README.md`](../../../wen/web/README.md) 与 [`docs/LOOP.md`](../../LOOP.md)，仓内两套系统的职责切分不能混同：

1. **`mirror/` 是面对开放、非受信任流体流（`S2_UNTRUSTED_SKETCH`）的「认识论隔离带与降维前哨」：**  
   它专门承接杂乱、未形式化、可能带提示词注入或自夸修辞的自然语言/工具动作流（`audit_claim`、`check_action`、`sketch_bridge`）。它的铁律不是「替大模型证明它很安全」，而是**零信任隔离（`can_certify_grounded = False`）、反洗白（受保护目标支配、区分 Use 与 Mention）、单调不擦除并（`NoErasure`），以及在无确定性见证时诚实退回 `OPEN_LOCUS`（`缺`）**。
2. **`wen/` 是剥除一切表面修辞后的「独立形式演算与多核认证引擎」：**  
   一旦前端把原始足迹（或受控陈述）剥去 `recommended_status` 等预判送入 `wen/`，无论是动作护栏里的 Dual-WASM 独立重算（`wen4_compiler_stage2.wasm` + `daoli_seed_wasm.wasm`），还是 `Wen-Core` / `wen-ti` + `wen/bridges/` 的零公理证明与 `↔` 桥，**裁决权完全收归形式核与 `WallTaint` 四壁**，绝不从 `mirror/` 的词面启发式继承真值。
3. **两者的真正接榫缺口在哪里？**  
   今天的接榫仅覆盖了「动作/提案足迹 $\to$ `WriteGraph` / `AirGapCut` 位图裁决」这一窄通道（且其运行时到 `Refinement.lean` `WireNodeCert` 的形式精化尚未证完）；在更广的「自然语言/古典文言陈述 $\leftrightarrow$ `wen/` 定理本体」通道上，由于 `wen4` 尚存 `172/256` 非保真旧债且未打通 `audit_claim` 对陈述与核项的比对，`mirror/` 才会在 `MIR-RRI-2` 上撞上 `9/9` `SINGLE_KERNEL_TRUST_BOUNDARY` 误报墙。

---

## 四、可证伪判据：什么证据会推翻本文的桥接主张？

依据 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) 与 [`ONE-WEN.zh.md#L302-L310`](../wen-unification/ONE-WEN.zh.md#L302-L310)，明确以下三条停机与反驳标准 `[反例/未定]`：

1. **对「神经流形对应」的反驳：** 本仓已在 [`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean) 与 `Dao.Learning.*` 证出了有限玩具构造，但若在真实预训练/微调 LLM 上（如后续 `EX` / `EMP1` 实测），`Two-Layer Induction` 或 `Residual/Welch` 预测持续出现如 `EX3-H1`（`ρ=0.028571`）或 `EX4-H1`（SNR `<1.25`）式的系统性失配且无法用可组合先验边界解释，则玩具级流形对应不能外推为全尺寸 LLM 解释。
2. **对「方案 D（带洞部分辨认 + 零回指候选核检）」的反驳：** 按照 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L298,L304) 的第 2 步切片检验——如果去掉模板后，无括号文本在离开逐条手写路由的情况下定不出类型，或者严格核检并列回指导致绝大多数真实句子陷死在 `缺` / `未` 中无法收敛，则「零模板加核外候选表即可处理流动文本」的架构预设不成立，必须承认需要显式中间境树表示或退回受控窄入口。
3. **对「桥接护栏收益」的硬红线（`DE-24` / `MIR-RRI-2`）：** 任何声称升级了「流动流 $\leftrightarrow$ 形式核」的桥接层（包括消除 `mirror/` 上游提取盲区与接入双核陈述比对的后续版本），若在未见、事前盲锁（prospectively blinded）的真实事故留出集上仍无法在精确度—召回率与误报率上显著击败简单来源基线（`B5c_provenance_only` / `Arm2_ProvenanceOnly`），即停止在该抽象层叠加新启发式规则，老实承认覆盖边界。
