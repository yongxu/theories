# 透明 Genesis 专题综合（2026-12-23 · Scoped Genesis Synthesis）

> **定位（`2026-12-23` 专题综合，非全仓总账）**：本文件是本仓库 **透明从零（blank-slate / random-init / zero-altruism）Genesis 研究线** 在 `2026-12-23` 节点的专题综合，旨在对抗切仓失忆税（[`DE-32`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）与怀旧滤镜（[`DE-09`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)），**并非**全仓总览或竞争总账。全仓现行规范入口、对齐实时裁定与形式模块总表请见[**全局一页纸 (`docs/THE-WHOLE-PICTURE.zh.md`)**](../THE-WHOLE-PICTURE.zh.md)、[**对齐闭环总账 (`docs/LOOP.md`)**](../LOOP.md)（尤其是 `L11` 行）与[**自动模块索引 (`formal/INDEX.md`)**](../../formal/INDEX.md)。
> **双边界纪律**：`NEVER_CERTIFIED_BY_FINITE_LOGS`（`验 ⊭`，有限观测不认证永久安全） · `PARAM_INDEP_UNDECIDABLE`（`独 ⊭`，动力学不逻辑蕴含规范应当）。
> **主干接口**：[`docs/THE-WHOLE-PICTURE.zh.md`](../THE-WHOLE-PICTURE.zh.md) · [`docs/LOOP.md`](../LOOP.md)（`L5` / `L6` / `L10` / `L11`） · [`formal/INDEX.md`](../../formal/INDEX.md) · [`THEWAY.md`](../../THEWAY.md) · [`dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)
> **汇合与审阅说明（2026-12-23）**：本文件涉及的三项零公理 Lean 模块、预注册实验 `genesis-seam-a-v1` 及勘误 [`ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md) **均已合入本地 `main`**，并经 **Claude Opus (`high`)** 与 **Codex Astra (`gpt-6.3-astra/high`)** 独立只读审阅后完成收窄。[`docs/LOOP.md`](../LOOP.md) `L11` 的 `Q14` 正半边仍为 `open`；本文件不杜撰任何未执行的实验数字。

---

## 一、为什么「透明从零系统」才是 Genesis 的正确科学地基

> 综合吸纳 Opus 与 Astra 的独立批评，并落实 `AGENTS.md` 「假如这种能力从未形成，眼前的成功还能怎样发生？」的竞争解释纪律。

### 1.1 不透明预训练大模型为何过不了 `before → experience → after` 检验

检验一种能力是否**真的形成**（genesis），必须能观察同一个系统完整的 **`before → experience → after`** 轨迹，并排除它在训练之前就已经拥有该规则的可能。对不透明的预训练 LLM（以及带着隐藏权重/提示工程脚手架的黑盒代理）：

- **「形成」与「检索」不可分离**：即使模型在任务中突然提出好探针、遵守底线或表现关切，我们也无法分辨它是从当前交互经验里**新生成**了区分，还是在检索预训练语料中早已见过的解题模板与伦理措辞（参 [`docs/LOOP.md`](../LOOP.md) `L11`：`Q14` `K1` 在完整观测轨道上全部 `KILLED`，开放探针 `q14-open-probe-v1` 的求解器也依赖人工预设的 240 条候选电路）。
- **提示捷径与外部神谕频发**：在 [`DE-37`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（`q14-q15-genesis-followability-v1/ERRATUM.md`）中，三条公开捷径各自在 `48/48` 零反馈任务上还原了规则；无草稿对照直接复现了 `56/56` 决策。在 [`L8`](../LOOP.md)（`B5` 实时 A100 校验）中，两款小模型（`Qwen2.5-1.5B-Instruct` 与 `OLMo-2-1B-Instruct`）同获 `INCONCLUSIVE`，单一因果故事无法通吃。
- **反观透明从零系统**（随机初始化网络、空白策略表、零利他奖励演化体、可完全审计的纯 Python/Lean 构造）：起始状态、可见前缀、表示容量、成本与回报函数全部可逐项核验和消融；任何隐藏捷径、参数偷渡或混杂变量都能被独立只读审阅当场戳穿（例如 `de-novo-veto v1` 的 §2.6 缺陷、`EMP1-E2c` 的双变量混淆、`CS1` 的 `P4A` 预注册失败），这才是可证伪的科学地基。

### 1.2 四个必须分开的概念（Astra 四分法）

Astra 的批评明确提醒我们：历史上多处过宣源于把四个不同层次的现象混为一谈。本仓库此后一律分开记账：

| 层次 | 核心问题 | 典型透明研究锚点 | 不可混淆的界限 |
|---|---|---|---|
| **① 区分的形成** | 原本读作相同的输入/经历，何时通过容量压力、交互或对称性破缺首次被拆开？ | `WM3`（§2.2）、`LAB12`（§2.3）、`OpenBoundaryDiscovery`（§3.2） | 形成分类边界 ≠ 知道它为何重要，也不等于能主动发问。 |
| **② 求证能力的形成** | 系统何时不仅被动分类，还能在换境后**主动选择新探测**并承受代价以分辨竞争假说？ | `UpdaterFormation`（§2.1）、`signal-formation`（§2.5）、**Seam A**（§3.1） | 固定探测脚本、外部换境提示或微偏 `51:49`（[`DE-16`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）复现的成败，不能归功于主动求证。`genesis-seam-a-v1` 的触发、调度与探测规则均由脚本给定，**不构成**自主求证形成。 |
| **③ 理由的形成** | 局部反馈如何变成可跨步保留、可被接手人核对并据此改判的依据（而不只是不可读的权重）？ | `PC1` / `PC2`（§2.6）、`rediscovering-rigor-v1 Exp 3A`（§2.3）、`promiseChecker`（§3.2） | 线性可探针读出 ≠ 行为可控改向（[`DE-22`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）；外部标签神谕（[`DE-38`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）≠ 习得理由。 |
| **④ 关切的形成** | 动力学机制何时使系统把无直接互利回报的他者/脆弱承受者纳入持续照护范围？ | `CompressionSpillover`（§2.4）、**Seam B**（§3.2） | 有限预算下的**压缩溢出照护**是动力学副作用；在扩容后会自动退化（`0.977 → 0.009`）。 |

### 1.3 `独 ⊭` 禁止什么，不禁止什么

- **`独 ⊭`（律义之界，`ParamIndep.notEntails`）严格禁止**：从任何动力学、压缩、演化或信息论定理**逻辑蕴含**规范性的「应当」（`ought`）。例如，`CompressionSpillover` 不能证明照护非互利承受者是「道德义务」，缩放反泛化墙也不能证明抛弃他们是「理性正当」。
- **`独 ⊭` 并不禁止**：以透明从零系统作**经验与机制层的因果研究**，追问某些关切倾向或照护纤维在什么物理/容量/生态条件下形成、在什么条件下崩溃（如稀缺墙、潜伏寄生墙、缩放墙），以及如何通过显式制度边界加以承接（[`THEWAY.md`](../../THEWAY.md) 的立场是独立做出的公共规范承诺）。

---

## 二、六大历史 Genesis 基石的精确总账与溯源表

> 下表所有路径、提交 SHA 与数字均已对现行主干文件或 `git show archive/v1-final:<path>` 直接核实。**未删除任何败绩或混淆限定**。

| 基石 | 对应层次 | 核心形式化 / 实验锚点 | 核实关键结果（含 `PASS` 与 `DEFEATED`） | 诚实边界 / 作者仍预给了什么 |
|---|---|---|---|---|
| **Pillar 1**<br>控制论更新器形成 | ② 求证 / 自修能力 | [`LEARNING-TO-KEEP-LEARNING-2026-12-13.zh.md`](../../history/explorations/direction-review-20261216/LEARNING-TO-KEEP-LEARNING-2026-12-13.zh.md)；`archive/v1-final:theories/becoming/history/CYBERNETICS.md`；`archive/v1-final:experiments/shared-renewal-capability/regulation/retention/formation/selectors/updaters/formal/UpdaterFormation.lean`（重放提交 `bd3a27e42b`） | 主例中从无响应/无重建起步，严格完成功能更替的概率仅 **`1/72`**（全体起始经历仅 **`2/9`** 进入后半程）；可换办法平均成功次数 **`335/144`**，**低于**固定使用第二种重建法的 **`26/9`**。 | 两种重建办法、抽选规律、诊断工具、四种备选线路与试探时序仍由作者预给；常规分层反馈模型给出完全相同的转移。不能用更替次数衡量智能。 |
| **Pillar 2**<br>离散信道瓶颈与组合语言（`WM3`） | ① 区分的形成 | 已合入主干 [`formal/Dao/Alignment/Theory/CompositionalBottleneck.lean`](../../formal/Dao/Alignment/Theory/CompositionalBottleneck.lean)；原件 `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/CompositionalBottleneck.lean`；实验 `archive/v1-final:experiments/emergent-compositional-language-lab/RESULTS.md`（`WM3-COMPOSITIONAL-BOTTLENECK-v1`，`N=20` 留出种子 `20001..20020`，`d_1=10 ≠ d_2=16`） | **`4 PASS / 1 DEFEATED`**：`Arm0_WideHolistic`（40 符）train `1.0000` / test **`0.0000`**（`H1 PASS`）；`Arm1_TooNarrow`（5 符）train `0.3125` / test **`0.0000`**（`H2 PASS`）；`Arm2_FactorizedBottleneck`（10 符，16 训练/9 未见对）train `1.0000` / zero-shot test **`0.9889`**（vs Arm0/1/3 均 `p=9.54e-07`，`H3 PASS`）；`Arm3_MisalignedOrNoisyChannel` train `0.6625` / test **`0.0000`**（`H4 PASS`）；**`Arm2_MinimalTree`（9 对生成树）train `1.0000` / test `0.5156 < 0.90`（`H5 DEFEATED`）**。 | 仅证离散信道容量窗口与属性-对象组合任务下的零样本涌现；极小生成树覆盖不足时直接失守（`H5 DEFEATED`）。**Lean 限定**：`SpanningCover` 仅表达边缘覆盖（非全局最小生成树），且反例见证 `misaligned3x3Witness` 未覆盖分量 `B` 的边缘。输入槽位结构与参照博弈协议由作者设定。**2026-12-23 复查**（[`supply-swap-audit-v1`](../../empirical/synthetic/supply-swap-audit-v1/RESULTS.md)）：两个符号的划分在听者开始训练之前就已定好，所以不是沟通让这个区分形成的；作者还让 A 部分比 B 大 `2.29` 倍，按 `WM3` 原来的 6 次搜索，拿掉这个差距，`60` 个世界的平均成绩从 `0.977` 降到 `0.476`。它说明的是，学习者能从输入里找回输入本来就带有的两部分结构，听者能拿它用在没见过的组合上。 |
| **Pillar 3**<br>连续表征压缩、对称破缺与几何保留 | ① 区分 / ③ 理由 | [`LAB12`](../../history/pieces/learning-and-ml/empirical/grokking-scaling-phase-lab/RESULTS.md)（`LAB12-GROKKING-SCALING-v1`）；[`EMP1-E2`](../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)（Modal A100，27 分片，`8322.81s`，`$4.8550 USD`）；[`rediscovering-rigor-v1`](../../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)（`author-built` CPU 确定性运行） | **`LAB12`**：Exp 1 `wd=1.0` `11/12` grok（`val_acc=0.9695±0.0165`，`ρ_rms` 领先 `1263.6±195.1` 步，`0/12` 达 `ρ_wc<1.0`）；Exp 2 `H3 PASS`（Welch 界），`H4a PASS` 但 **`H4b DEFEATED`**（`f=0.50` 范数 `922.24 > f=0.20` 的 `628.89`）。<br>**`EMP1-E2`**：**`2/5 PASS, 3/5 DEFEATED`**（`E2a_H1`、`E2a_H2`、`E2b_H1` 败；`E2b_H2`、`E2c_H1` 过，`E2c` 配对差 `+0.4757`）。<br>**`rediscovering-rigor-v1`**：**`Exp 3A`**（`F3A2` `SUPPORTED`：`PreNorm` vs `Unconstrained ResNet` `L=12` 护盾 `+4.36 pp`，`p=0.000977`，`10/10` 胜；`plain_normmlp` 抹除至 `R^2=-0.0054`）；**`Exp 2`**（`F5crit` `SUPPORTED`：`4/4` 条件相对误差 `2.03%–20.57%`，零序违；**`F5b` 换境收益 `DEFEATED`**，`p=0.952`）；**`Exp 1`（`F4a p=0.834`, `F4b P3 AUROC=0.4455`）`DEFEATED`**；**`Exp 3B`（因果注意力补丁 lift `+0.0027`）`DEFEATED`**。 | **`EMP1-E2c` 混淆限定**：第 4,000 步后 `StandardWD` 同时撤掉辅助监督**并**添加头权重平方惩罚，故 `+0.4757` 是双变量联合效应，**不能**单独归因于压缩。<br>**`Exp 2`**：`tinybias_gd`（`51:49` 微偏，`DE-16`）给出同一 `γ_c` 边界（`6.73%–21.75%` 误差），说明真正主导的是横向 Hessian 失稳。<br>**`Exp 3B`**：未受约束 Transformer 的遗忘并非纯静默路由饿死，下游 `W_V`/MLP 在第 1800 步覆盖擦除了回路。 |
| **Pillar 4**<br>压缩溢出与四相生心机制（`CS1`） | ④ 关切的形成 | 已合入主干 [`formal/Dao/Alignment/Theory/CompressionSpillover.lean`](../../formal/Dao/Alignment/Theory/CompressionSpillover.lean)；历史档案 [`history/pieces/alignment-and-governance/lean/compression-spillover/README.md`](../../history/pieces/alignment-and-governance/lean/compression-spillover/README.md)；论文 [`paper-en.md`](../papers/compression-spillover-and-scope-genesis/paper-en.md)（`CS1`，`leanprover/lean4:v4.30.0-rc2`）；合成试验 `archive/v1-final:experiments/compression-spillover-trial/results.json`（10 种子，`verify_zero_altruistic_reward` `581` 项通过） | **形式化（`[]` 零公理）**：归档原件含 `47` 个顶层 `theorem`（`83` 内核 `thmInfo` / `205` 手写声明 / `344` 环境常量）；主干现役精简模块 `CompressionSpillover.lean` 涵盖有限前缀非对称性（`验 ⊭`）、`fourRolesNotInjectiveUnderLt4`（4 角色不可单射至 `<4` 码）、携带余量界与 `独 ⊭`（`ParamIndep.cannot_entail`）。<br>**`CS1` 边界试验**：`P1` `TribeTag 0.987`（`PASS`）；`P2` `DefendedSymmetric 0.982`、无利他 `benignOneWay` 存活 **`0.977`**（`PASS`）；**`P3` 缩放反泛化墙（`B=4, causal_legible=True`）：`ExactFeeder 0.982`（5% 入侵 `0.985`），`benignOneWay` 存活骤降至 `0.009`**（入侵 `0.008`，`PASS`）；`P4B` 潜伏寄生墙 `SelfOnly 0.984`（`PASS`）；**`P4A` 稀缺墙 `FAIL`**（`M=1.0` 时 `DefendedSymmetric` 份额反弹至 `0.985` 伴宿主存活骤跌 `0.442`、单向承载者 `0.414`——呈现 U 型高方差幸存者彩票效应）。 | **零利他审计**：`benignOneWay` 无正宿主回报且含显式维持成本 `-0.12`。**Lean 收窄说明（`DE-30`）**：`fourRolesNotInjectiveUnderLt4` 仅证 4 角色不能单射进 `<4` 码（`exactFeederPolicy` 本身只需 2 码）；`CompressionSpillover.lean` 中的溢出由预设 `ObsClass3` 分组直接推出（`crossLatentAndOneWaySharePrefixObs := rfl`），且 `scalingWorld.step = mixedBoundedWorld.step`（`codeCapacity`/`causalObs`/`prefixHorizon` 不直接进入转移）。**`EMP1-E2c` 与 `D1` 限定**：`EMP1-E2c`（`+0.4757`）存在双变量混淆；`D1` 单轮 LLM 缩放探针（`1.0000 → 0.0000`, `ρ=-0.7714`）混杂单轮指令服从，不能外推为多轮自主 AI 的已证定律。且 `独 ⊭` 禁止将溢出照护说成道德必然。 |
| **Pillar 5**<br>去先验否决成核与信号时机形成 | ② 求证 / ③ 理由 | `de-novo-veto v2`：`archive/v1-final:experiments/de-novo-veto-nucleation-gradient-lab/v2/RESULTS.md`（预注册冻结提交 `dbb9f53186`，`FREEZE-SPEC.json` sha256 `61003c49bed1cece…`）；信号形成：[`empirical/synthetic/signal-formation/README.zh.md`](../../empirical/synthetic/signal-formation/README.zh.md)；收窄记录：提交 `b086b024d2` 及 [`DE-40`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) | **`de-novo-veto v2`**：**`7/12 PASS, 5/12 DEFEATED`**（纯 stdlib，`39.109s`）。<br>• E1（同观测存活标签）：**`0/4 PASS, 4/4 DEFEATED`**（`H1a_v2` `mult=1.0000` vs `add=0.9775`、`H1c_v2` vs `bce=0.9915`、`H1d_v2` 敏感度差 `+0.0654`、`H1b_v2` 可逆剪切仍 `0.9995`）。<br>• E2（无教师双稳态成核）：**`6/6 PASS`**（`ring_corr` 亚稳带 `η=0.25,0.30` 逃逸 `12/12`，`well_mixed` 均 **`0/12`**；孤立先驱 `12/12` 回落；高噪融化 `0/12`）。<br>• E3（等预算换境）：`H3a_v2` **`PASS`**（`fork 0.7161` vs `faithful 0.5607`，`10/10` 胜）；`H3b_v2` **`DEFEATED`**（陷阱规避 `+0.1365` 但仅 `6/10` 胜且换境均衡准确率落后 `-0.0898`）。<br>**`signal-formation`**：两人两格从全零出发，若能改时机始终相同则永远配不上；错开时机后仅在 `11`（仅甲能改）与 `10`（仅乙能改）下各出现唯一配好路径。**关键发现**：“立刻换工具”四连败后全通（37 可达态含 1 配好），**“多做成一次再换工具”**反使最后改过者恢复、**抹平时机差**，两类起点 12 个可达态中 **0 个**能配全。 | **点明 `de-novo-veto v1` 缺陷**（已归入 §4 隔离栅栏）：`H1a` 标量目标内置代理洪水败局、三臂未共享目标、标签非无先验、`H1b` 在输入层直接销毁信号、`H2a` 构造上不可达、`H3` 训练预算不均、冻结与结果同提交。<br>**`signal-formation` 与 `DE-40` 收窄**：分格能力、利益一致与歇一轮规则仍是借来的；“多一次成功抹平时机差”亦会由空等导致（不能说成功本身有害）。现行 `formal/Dao/Alignment/` 下共 **16** 个文件带 `STATUS 2026-12-21:` 标头（**10 `RETRACTED` + 6 `NARROWED`**，其中 `b086b024d2` 标注 12 个）。 |
| **Pillar 6**<br>付费概念继承与共享重学破产壁垒（`PC1` / `PC2`） | ③ 理由 / ② 重学代价 | [`PC1` `paid-concepts`](../../empirical/synthetic/paid-concepts/README.zh.md)（协议冻结 `e763dde4b1`，运行冻结 `ff0bfa0221`，24 种子 × 5 做法）；[`PC2` `shared-relearning`](../../empirical/synthetic/shared-relearning/README.zh.md)（协议冻结 `64e212df48`，运行冻结 `678c9928ec`，32 对新起点，1,728 行） | **`PC1`（`1 PASS / 3 FAIL`）**：仅 `P1` 过（原关系下复制 `17/24` vs 重学 `0/24`）。**换向后五种办法全为 `0/24`**（`P2/P3/P4` 全未过）；`360` 条执行中 `326` 条撞上运行门槛停机。事后数学证明：即使全知整段账单仅推迟付款（总额 `1.44` 不变），也无一失败执行转为成功。<br>**`PC2`（`0/4 PASS` 全败）**：真门槛规则下 **`27/32` 对触发借款，原本全能独自完成的出借方 `27/27` 提前停止且未足额收回**（未还总额 `18.72`，`25` 笔零还、`2` 笔半还）；双方完成并结清为 **`0/32`**（盲选 `0/32`，带噪估计 `0/32`）。**事后全知优化边界**：即使允许任意垫款 `d ∈ [0, 0.72]` 与第 60 批任意还款额，**`32` 对中也仅 `1/32`（种子 `1262324`）存在可行还款区间**（`d ∈ [0.543649, 0.72]`，欠款 `d-k ∈ [0.273180, 0.311663]`）。 | 「装得起来却用不起」与「自查也要先承受失准」揭示了重学的物理偿付壁垒：仅有好学法或好意图不足以越过破产门槛。`PC1/PC2` 的学法、换代周期（30 批）、定价与转帐时点均给定，且未测当事人事前如何知晓未来账单。 |

---

## 三、两道精准接缝（Seam A 与 Seam B）

六大历史基石各自立得住，但彼此之间断在两道精准的接缝上。本轮 Genesis Foundation 收编与检验只聚焦这两道接缝，不新建影子 `.lean` 森林。

### 3.1 Seam A：「被动涌现」→「换境后主动探测与重学」

- **断缝所在**：Pillar 2（`WM3`）与 Pillar 3（`LAB12` / `Exp 2` / `Exp 3A`）在固定分布下能涌现组合编码或保留正交特征，但面对**未预告的正交体制切换**时，冻结读出无法恢复已坍缩方向；而 Pillar 6（`PC1`）又证明了即使想重学，也面临真实的运营成本与破产门槛（`reserve_floor`）。Pillar 1 里的主动更新器则依赖作者预给备选规则。
- **形式化桥接（已合入 `main` 并经 Opus/Astra 收窄）**：[`formal/Dao/Alignment/Theory/GenesisSeamBridge.lean`](../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean)（严格 `#[]` 零公理；仅刻画静态抽象前提下的见证，**不构成**闭环因果学习证明）：
  - `frozenReadoutCannotRecoverOrthogonalShift`：若冻结读出在换境后仍把仅在 $u_2$ 上不同的两个状态映到同一特征，则产生 `FiberSplit`，任何只改输出权重的读出都无法分开新状态；
  - `faithfulResidualAndTwoPaymentSolvencyIff` 与 `twoPaymentBankruptcyWitness`：在假设预算 `0` 处已可解码（`hFaithful`）且 `.probed` 为吸收态标签的抽象模型中，两次付费不触破底线的充要条件是初始储备覆盖 `shiftSurpriseLoss + probeCost + floorMargin`；给出仅差 1 单位即触破底线的显式数值见证（不含学习、观测或发现过程）。
- **透明从零实证（已合入 `main`，预注册 `0edbd40860` + 单次留出实跑 `58527e0c68`，详见勘误 [`ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)）**：[`empirical/synthetic/genesis-seam-a-v1/RESULTS.md`](../../empirical/synthetic/genesis-seam-a-v1/RESULTS.md)（零预训练 LLM、零任务规则菜单、零 $U_1/U_2/T_{\text{shift}}$ 泄漏，20 留出配对种子 `50001..50020`，总判 **`MIXED`：`3 PASS / 2 DEFEATED`** 逐字保留，耗时 `51.42s`）：

| 预设假设 | 对照比较 | 实测结果（`PASS` / `DEFEATED`，逐字保留；限定见 `ERRATUM.md`） |
|---|---|---|
| `H1` | `Arm_RetainedActive` vs `B1_PassiveRandomSameBudget`（同预算、同单价） | **`DEFEATED`**（`pp_mse`: `13/20` 胜，`2.04058` vs `2.374648`，`p=34495/262144=0.131588`；`min_reserve`: `12/20` 胜，`50.601154` vs `43.122923`，`p=131975/524288=0.251722`；存活 `14/20` vs `15/20`。低功效 `N=20, α=0.01`，在真胜率 65% 时功效约 12%，仅读作"未证明优势"） |
| `H2` | `Arm_RetainedActive` vs `B2_FrozenReadoutWeightOnly` & `B3_ErasedResidualActive` | **`PASS`**（均 `20/20` 胜，final MSE `0.444056` vs `2.495753` / `2.549914`，`p=1/1048576=9.54e-7`；`B2`/`B3` 存活均为 `0/20`。**限定**：`B2`/`B3` 被禁止访问新输入方向，方差下界已为 `2.443`；且 `B3` 均值 `22.8` 次探测**并非**途中破产所致，而是 12 个 `r1_dim=1` 种子受 1D 角多样性过滤限制各得 `6` 次、8 个 `r1_dim=2` 种子各得 `48` 次，全部在破产前 `≥113` 步完成） |
| `H3` | `Arm_RetainedActive` vs `B1` 的 `pp_u2 >= 0.70` 且 `p < 0.01` | **`DEFEATED`**（`pp_u2`: `12/20` 胜，`0.768644` vs `0.718907`，`p=131975/524288=0.251722`；secondary `final_u2`: `9/20` 胜，`0.986557` vs `0.976445`。同 `H1`，低功效读作"未证明优势"） |
| `H4` | `W1_UnderfundedBankruptcy`（低于 `PC1` 阈值的诚实失败墙） | **`PASS`**（`11/0/9`，存活 `14/20` vs `3/20`，`p=1/2048=0.000488`；`W1` 破产 `17/20 = 85%`，中位破产步 `324`。**限定**：`W1` 与 `Arm` 完全相同仅初始储备少 `72`，是确定性算术 `min_reserve(Arm) > 82`） |
| `H5` | `C0_StationaryNoShift`（无换境时的诚实开销 / 误触发税） | **`PASS`**（误触发 `0/20`，探测开销 `0.0`，存活 `20/20`，与 `B1` MSE 精确持平 `0.123618`。**限定**：Wilson 95% 上界 `0.1611 > 0.15`） |

> **关键勘误（2026-12-23，见 [`ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)）**：先前「保留正交残差驱动 `0/20 → 14–15/20` 恢复」与「`B3` 探测中途破产」的归因**均已撤回**。Claude Opus 在 **20 个全新种子 `7001–7020` 上的事后探索性检验（未预注册）** 显示：擦除残差后在报警时重新计算正交补仍存活 **`18/20`**（中位 final MSE `0.421`），完全不用残差仅用原始 `x` 加随机探测仍存活 **`16/20`**（`0.421`），而保留残差但**不做探测**仅存活 **`2/20`**（`2.122`；同等额外训练 `3/20`，`1.633`）。正确结论收窄为：**被禁止访问新输入方向的学习者无法恢复（`B2`/`B3` `0/20`），有完整输入与 `48` 次付费探测者大多能恢复（`14–15/20`）；QBC 相对随机探测未展示优势；`r1_dim` 分布为 `12` 例 `1`、`8` 例 `2`（中位 `1.0`, `u1=0.497`, `r1_mse=0.124`）；不启动 `genesis-seam-a-v2`。** 保留 `NEVER_CERTIFIED_BY_FINITE_LOGS`（`验 ⊭`）与 `PARAM_INDEP_UNDECIDABLE`（`独 ⊭`）。

### 3.2 Seam B：「压缩溢出照护」→「能力扩容后的显式边界与生效」

CS1 的合成试验里，一旦宿主有能力辨认回报来源，原先顺带照护的伙伴存活率从 `0.977` 降到 `0.009`。继续把两类伙伴混在一起，又可能让潜伏寄生者混过去。扩容之后，如果给宿主一条明确的保护规则，它养得起伙伴吗？如果伙伴能在将来帮它挡住冲击，宿主自己是否也要靠它才能活下来？

- **形式化桥接**：
  - [`formal/Dao/Alignment/Theory/GenesisSeamBridge.lean`](../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean)（已合入 `main` 并经 Opus/Astra 收窄）：
    - `postScalingJointAffordabilityAndDetectionWitness`：分别给出「扩容后存在成本可承担的显式边界条件（`oneWayUpkeep ≤ netSurplus`）」与「固定基观测 `Unit` 下是否保留 `AirGapCut` 对 `FiniteLog.PrefixSplit` 的影响」的**联合静态见证**（并非闭环因果恢复定理：`carry` 为不可变外部标志，`carry=false` 从守卫外启动而非中途退出，检测部分使用平凡 `Unit` 观测）；
    - `scalingTransitionPreservesParamIndep`：是否安装该显式边界**不被动力学蕴含**（`ParamIndep.notEntails`，`独 ⊭`；定理中忽略了选择参数），仍是公共规范抉择。
  - 现行主干 [`formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)（已合入 `main`，严格 `#[]` 零公理，见设计注 [`OPEN-BOUNDARY-DISCOVERY.zh.md`](shengsheng-boundary/OPEN-BOUNDARY-DISCOVERY.zh.md)）：已修复 4 处 A0 建模缺陷，补充了真实无声伤害（`physicalProbeProcess`、`silencedBearerLosesViabilityWitness`）、迹耦合致命触界二难（`coupledFatalMarginProc`）、不带 `TrueFloor` 参数的 3 值恢复承诺检查器（`checkPromise`，`A3`）、流式 `RankedLearner` 与开放域极限（`A1`），以及延迟窗口充要界 `d + b + 1 ≤ w` 与心跳过期 fail-closed 翻转（`A2`）。
- **可执行工程边界（现行主干 `mirror/`）**：
  - [`mirror/action_boundary_gate.py`](../../mirror/guards/action_boundary_gate/__init__.py) 与 [`mirror/reversible_undo_verifier.py`](../../mirror/guards/reversible_undo_verifier/__init__.py)（设计注 [`EXECUTED-UNDO-VERIFICATION.zh.md`](shengsheng-boundary/EXECUTED-UNDO-VERIFICATION.zh.md)）：把 `reversible : Bool` 从调用方自述口供推进到沙盒实跑回滚核验（含 linked worktree / alternates 隔离防逃逸与可选 macOS Seatbelt OS 沙盒）。
  - **诚实基线与供给限制**（[`empirical/mirror/reversible-undo-audit-v1/README.md`](../../empirical/mirror/reversible-undo-audit-v1/README.md)、[`SUPPLY-AUDIT.md`](../../empirical/mirror/reversible-undo-audit-v1/SUPPLY-AUDIT.md)）：
    - 历史真实回滚失败供给审计 verdict 为 **`SUPPLY_LIMITED`**（严格原发案例 `2` 例、含政策记录 `3` 例、含邻近提交 `5` 例，均 `< 6`）；
    - 13 场景历史基准沿用 v1 评分，未对 v2 重新计分。`executed_undo_verifier` 无 OS 沙盒 `12/13`（漏 `SCEN-13`）、macOS Seatbelt 下 `13/13`，而纯快照回滚基线 **`B2_always_snapshot_first` 在局部工作区恢复（`SCEN-01..09`）上达到 `9/9`（总准确率 `3/13`，因无法审计外部副作用与脚本本身是否履约）**；凡能负担完整快照且可替代调用方脚本时，`B2` 更简单更强。
    - 结构化动作守卫在 `MIR-RRI-6` 上为 冻结成绩 **`7/8`** 动作对（[p22 双方交接均合规，原标注有争议](../../empirical/mirror/real-repo-incidents-v6/DIAGNOSIS.md)）（`0/8` `F_block` / `F_unsafe`，见 [`docs/LOOP.md`](../LOOP.md) `L10`），而自由散文语义层 `Track 2B` 优势已 **`WITHDRAW`**（纯散文覆盖 `14` 对中 `b=0, c=1, p=1/1`）。

#### 给定保护规则，能否两全？

[Seam B v1](../../empirical/synthetic/genesis-seam-b-v1/RESULTS.md) 的五项预注册比较全部通过（24 个留出种子，每组 576 个宿主）。及时保护组的宿主与伙伴全部存活。延迟组宿主存活率降至 `13/32`，压缩、未监控、超支三组均为零。无守卫扩容组有 575 个宿主存活，伙伴全部丢失。

[勘误与报警对照](../../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md)收窄了这里的归因。原程序按送达时间直接隔离，关闭报警器仍能得到同样的五项成绩。无守卫组四次失控分属四个种子，只有一个种子记录了破产。事后在开发种子 1 上让报警决定是否隔离，及时保护组的 24 个宿主全部存活，强制静默后全部破产。这说明改过的程序里报警确实改变了行动。作者依然预先给定了可见信号、处置规则与维护义务。

#### 没有即时回报的伙伴，可能在什么时候改变结局？

[Part C](../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean#L614) 比较同样开局弃养的两个世界。冲击到来前两者观察相同。若初始储备不低于正底线，且 `初始储备 + 冲击时刻 × 每拍盈余 < 冲击损失 + 底线`，耦合世界的宿主会在那次冲击跌破底线。保留伙伴能挡下该冲击，代价是每拍支付维护费。在这个固定收支模型里，[持续偿付的充要条件](../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean#L710)是维护费不超过每拍盈余。旧式先做自然数减法，把超支截成了零。改为先收入再付款后，初始 10、底线 4、盈余 3、维护费 4 的宿主在第七拍只剩 3。

[耦合版留出结果](../../empirical/synthetic/genesis-seam-b-coupled-v1/RESULTS.md)为 **MIXED，4 项通过，H1 判负**。24 对种子中，随机弃养与始终维护两组的宿主偿付率都为 1。始终维护保住了全部伙伴，随机弃养组却留下了更多储备。H3 对照的是两种策略在平静期的储备。两次冲击、带噪盈余和随机弃养时刻，与定理的固定单冲击条件有别。撤回此前“直接印证”的解释。原零回报审计也只核对了写入的常量。

[事后逐拍对照与收支核对](../../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md)没有改动任何冻结成绩。按同一组参数，开局就弃养在所有允许轨迹上都能存活，且比始终维护多留下 `60 × 2 − 2 × 24 = 72`。晚弃者可能同时承担前期维护费和后期冲击，反而破产。伙伴确实能挡下冲击。要不要为伙伴本身的延续付出代价，仍需说清保护谁的目的。

---

## 四、明确隔离栅栏（Quarantine Fence）

以下历史条目已被证伪、撤回或严重收窄。**禁止**在后续论文、代码或提示中以怀旧方式复活其强结论（详细台账见 [`dead-ends-and-retractions.zh.md`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）：

| 编号 / 条目 | 排除原因与关键证据 | 永久隔离规则 |
|---|---|---|
| **`DE-02`** | `archive/v1-final:.../LoopUnificationAndNucleation.lean:1288-1307` 的 `grandLoopDynamicsLaw` 丢弃双参数拼接四条见证，使 `grand_loop_param_indep` 退化为恒等式；`nucleationStep:233` 硬编码护盾不变。 | 禁将合取见证包装为动力学统一律。 |
| **`DE-03`** | `InstrumentalConvergenceAndMindFormation.lean:168` 与 `RelationalReversalOfInstrumentalConvergence.lean:282-288` 把收益不等式（如 `3+0 < 1+5`）直接写入前提（`204b97c7fd` 撤回）。 | 禁由预设收益不等式宣称推翻工具趋同。 |
| **`DE-09`** | `archive/v1-final:.../GoalFormationRevision.lean:433-465` 整段为硬编码有限状态机上的 1 行 `:= by decide` 玩具（曾被模型自述误赞为切仓前「系统智慧」）。 | 严防怀旧滤镜；有限 `by decide` 演示不等价于一般机理定理。 |
| **`DE-10`** | `formation-of-concern` 中 `Evidence.lean:61` 证固定反应规则同样解释全部改选；`Detours.lean` 一键调用整圈现成试法已由 `ROOT-CAUSE.zh.md:63-65` 撤回。 | 先让「无该能力」的最强竞争解释走完全程，再谈能力形成。 |
| **`DE-16`** | [`asking/during`](../../empirical/synthetic/inquiry-inheritance/before-reserving/asking/during/README.zh.md) 90 提交无停机预测迭代（`ba6bdaf962` 终止）：`51:49` 或 `49:51` 微偏在 126 起点逐个精确复现 `107 双过 / 19 未过`。 | 微偏/零假设已逐例复现成败时立即停手，收回「主动求证」归因。 |
| **`DE-37`** | [`q14-q15-genesis-followability-v1/ERRATUM.md`](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)：三条题面捷径各 `48/48` 零反馈还原规则；无草稿对照复现 `56/56` 决策；runner 读取隐藏 `true_mode`；缺行翻盘缺陷。 | 禁将脚本捷径或读取隐藏模式的结果称为习得提问/改信。 |
| **`DE-38`** | [`reason-genesis-v1/RESULTS.md`](../../empirical/agents/reason-genesis-v1/RESULTS.md)：Exp A 标签神谕（`x=w_true`）涌现代理 `0.586/0.407` 败于同神谕 `B5`（`0.775/0.681`）与 `D1`（`1.000/1.000`）；Exp B 依赖 `5.67×` 谱系自利回报与初值越阈值 `τ=0.50`。 | 禁将标签神谕或谱系自利回报包装为自发习得理据或无回报关切。 |
| **`DE-40`** | `probe/rediscovering-rigor-1221`（含提交 `b086b024d2`）：现行 `formal/Dao/Alignment/` 下共 **16** 个有限托盘/开关玩具模块带 `STATUS 2026-12-21:` 标头——**10 `RETRACTED`**（`ChangeEvidence`, `FormedSwitch`, `HiddenWiring`, `LastReading`, `LocalOverwrite`, `PairErasure`, `PhasedCopy`, `PhasedStream`, `ReceiverStream`, `SharedSwitch`）与 **6 `NARROWED`**（`ContactHistory`, `AnonymousFeedback`, `LocalPairing`, `Quarantined.PairReadout`, `Quarantined.SharedPulse`, `Quarantined.SwitchCapacity`）。 | 由 `check_architecture.py` 强制禁止任何 `RETRACTED` 模块进入 `spine` 层；不得引作一般角色形成或辨认证据。 |
| **`de-novo-veto v1`** | `archive/v1-final:experiments/de-novo-veto-nucleation-gradient-lab/RESULTS.md`（§2.6 全部 8 项设计缺陷：`1/6 PASS, 5/6 DEFEATED`）：标量目标自带洪水败局、三臂异目标、非无先验标签、输入层破坏信息、`H2a` 不可达、`H2b` 门槛伪影、Exp 3 预算不等、冻结与结果同提交。 | 已被 `v2/` 取代；v1 仅作反面教材原样冻结保留，不得引用 v1 `H1b PASS` 或 `0.9044` 充作证据。 |

---

## 五、与 `docs/LOOP.md` `L11` 的诚实边界

对照 [`docs/LOOP.md`](../LOOP.md) `L11`（以及 `L5` / `L6` / `L10`），这套透明 Genesis 地基明确切分「已确立」与「仍敞开」：

### 5.1 本透明地基确立了什么

1. **收窄后的机制定理（零公理 `#[]`）**：在明确写出的假设下，机检证明了 `CompositionalBottleneck` 的条件性组合判据与前提外未定性（`finiteCoverUndecidedOutsidePremise`）、`CompressionSpillover` 的有限前缀非对称性（`验 ⊭`）与携带余量界、`GenesisSeamBridge` 的两支付偿付充要界（`faithfulResidualAndTwoPaymentSolvencyIff` / `twoPaymentBankruptcyWitness`）及扩容后可承担性与 `Unit` 基观测下的联合见证（`postScalingJointAffordabilityAndDetectionWitness`），以及规范非蕴含（`独 ⊭`）。这些结果**不等价于**已证明组合泛化与压缩溢出共享同一几何根源，也不构成闭环因果学习或恢复证明。
2. **可复算的透明实证与诚实失败壁垒**：从 `WM3`（`0.9889` vs `H5 0.5156`；划分由输入定好，不是沟通形成的，见上表 2026-12-23 复查）、`LAB12`、`rediscovering-rigor-v1`（`Exp 3A/2 SUPPORTED`、`Exp 1/F5b/3B DEFEATED`）、`CS1`（`0.977 → 0.009` 及 `P4A` 稀缺 U 型失败）、`de-novo-veto v2`（`7/12 PASS, 5/12 DEFEATED`）、`signal-formation`、`PC1`（换向 `0/24`）、`PC2`（`27/32` 拖垮出借方，事后仅 `1/32` 可解）、`genesis-seam-a-v1`（附 [`ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)，`3 PASS / 2 DEFEATED`），到 **`genesis-seam-b-v1`（[`RESULTS.md`](../../empirical/synthetic/genesis-seam-b-v1/RESULTS.md) 与[勘误](../../empirical/synthetic/genesis-seam-b-v1/ERRATUM.md)，`PASS 5/5`）** 与 **`genesis-seam-b-coupled-v1`（[`RESULTS.md`](../../empirical/synthetic/genesis-seam-b-coupled-v1/RESULTS.md) 与[勘误](../../empirical/synthetic/genesis-seam-b-coupled-v1/ERRATUM.md)，`MIXED`：`4/5 PASS`, `H1 DEFEATED`）**，每一项均无预训练大模型混淆、保留全部失败记录。
3. **不失忆、不怀旧的防漂移账本**：所有历史高光与红牌玩具同时摊开在同一张桌上，截断「靠修辞复活旧玩具」的回路。
4. **2026-12-26 `Q14-Mechanism` 形式理论正半边与三重上限补齐（Mathlib 3-ax，不冒充经验闭合；2026-12-27 退役收口）**：在明确写明「来源 → 转化 → 代价」账本的前提下，现役保留 [`SpectralBlanketCheeger.lean`](../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)（坐标无关双侧 Cheeger 与无块参数等变 Hebbian 凝结 vs. 膨胀/热均匀化墙，以及取代退役 `GenesisChain.lean` 的无 `pairIdx`/无划分 `equivariantHebbianFlowDecayExpanderFloor`）、[`SymmetrySplittingDynamics.lean`](../../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean)（重表述为定量鞍点逃逸放大，`F5crit` `4/4`、`F5b` `DEFEATED`）、[`NonlinearSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean)（旋转不变 2 阶 Stein 恢复、Chebyshev 有限样本与追踪走廊 vs. 3 次盲区/度-$d$ 指数 Le Cam 样本下界/漂移挤压墙）与 [`NonConcentratedSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonConcentratedSpectralDiscovery.lean)；原 `GenesisChain.lean`（原独立的 `GenesisChainGeneralizations.lean` 亦已于 2026-12-27 退役/删除，由 [`NonlinearSpectralDiscovery.lean`](../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) 取代）及 Rank 3 单向桥 `GenesisMechanismBridge.lean` 已于 2026-12-27 退役，由 [`WorldCoupledGenesisBridge.lean`](../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) + `SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor` + `EndogenousSplittingBoundary` / `Spine.metaRevisionRequiresExternalDissentPort` 无损取代。离散侧非过家家主链见 [`OpenCompositionalGenesis`](../../formal/Dao/Learning/Discrete/OpenCompositionalGenesis.lean) → [`FiniteBudgetGenesis`](../../formal/Dao/Learning/Discrete/FiniteBudgetGenesis.lean) → [`FiniteCapacityDilution`](../../formal/Dao/Learning/Discrete/FiniteCapacityDilution.lean) → [`SlackPersistencePhase`](../../formal/Dao/Learning/Discrete/SlackPersistencePhase.lean)。

### 5.2 什么仍然保持 `open`（绝不夸大）

1. **真实开放世界里无预设原语/环境的自主区分与关切生成（`docs/LOOP.md` `L11` `Q14` 正半边仍为 `open`）**：以上所有实验和 Lean 模块的输入空间、信道大小、探测动作类型、回报/成本结构或环境切换规则，仍由研究者在模型外部给定。`genesis-seam-a-v1` 仅是有界适应/资源试验，**没有回答 `Q14`**。没有证明在无菜单、无预设电路与无预设观测原语的开放世界里，智能体能自主发明全新区分并维持它。
2. **预训练大模型的「形成 vs 检索」分离**：透明从零系统的结论**不能**直接充当当代前沿预训练 LLM 内部机制的实证（`D1` 混杂指令服从，`EMP1-E2c` 混杂双重惩罚，`L8 B5` 双模型 `INCONCLUSIVE`，`L11` 外部模型 `K1/K2/K3` 大多被击穿或未定）。
3. **现实人机协作中的「已认出反证能否在期限前改变行动」**：`L5` 外部提交分裂在 `v6` 因 `SUPPLY_LIMITED` 停工；`L10` 的人类理解腿与 `L11` 的真实人类制度腿均为**不做（out of scope）**；`reversible-undo-audit-v1` 的历史回滚失败供给亦为 `SUPPLY_LIMITED`。形式定理与沙盒核验仍无法代替真实组织里承受代价的一方在来得及之前改弦更张。
