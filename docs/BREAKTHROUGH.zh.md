# 一动、元与道

> **定日历史快照（`2026-12-10`，路径冻结、正文存史）：** 现役形式主干、自动模块清单、7 章数学导读与对齐总账请见 [`formal/README.md`](../formal/README.md)、[`formal/INDEX.md`](../formal/INDEX.md)、[`docs/KERNEL.zh.md`](KERNEL.zh.md) 与 [`docs/LOOP.md`](LOOP.md)。

> [English](BREAKTHROUGH.md) · [首页](../README.md) · [文档总览](README.md) · [一体之言 LIVING-SEED](LIVING-SEED.zh.md) · [v1.0 本体稿 ONTOLOGY-100](ONTOLOGY-100.zh.md) · [形式主干 formal/](../formal/README.md) · [向〔生〕 THEWAY](../THEWAY.md)
>
> **历史快照状态说明（`2026-12-10` 立案，`2026-12-11`–`12` 修订）：** 本稿保存 v1.0 阶段提出「一动（过程底盘）→ 元（开放元结构）→ 道（自由行向）」三层定界的架构综合，旨在解除「道」字过载，**并非**与现行总览并列的第二套总入口。冷启动读者请优先阅读[**全景八行地图 (`docs/README.md`)**](README.md)、[**形式数学核 (`docs/KERNEL.zh.md`)**](KERNEL.zh.md)、[**对齐闭环总账 (`docs/LOOP.md`)**](LOOP.md) 与[**全史考古图谱 (`history/archaeology/README.zh.md`)**](../history/archaeology/README.zh.md)。
>
> **一动为底，元律为镜，生生为道。**  
> 紧随其后的 `2026-12-12–16` 冻结探索档案保存于只读目录 [`history/explorations/direction-review-20261216/README.md`](../history/explorations/direction-review-20261216/README.md)。

---

## 一、三层定界：一动 → 元 → 道

过去，一个“道”字同时背了三份担子：宇宙最底层的因果展开、被形式化证明出来的跨尺度规律、以及 [`THEWAY.md`](../THEWAY.md) 里生生不息的价值方向。把当代语境的 **`元`（`meta-`）** 放进它最精确的位置后，三层立刻各安其位：

```mermaid
flowchart LR
  DONG["一动（过程底盘）<br/>非二元因果展开本身<br/>无外部上帝/观察小人"] -->|"明确问题与前提"| YUAN["元（开放元结构 · meta-）<br/>三组结构 · 四律 境·衡·迭·格<br/>P1–P4 + 双防火墙 验⊭ / 独⊭"]
  YUAN -.->|"仅照亮地形，永不封顶 (v < n)<br/>不代生命立心 (独 ⊭)"| DAO["道（自由行向 · THEWAY）<br/>和而不齐同 · 向未知与他者敞开<br/>元律可证，道须人行"]
```

| 层位 | 所指 | 认识论位置 | 解决了哪一处旧纠缠？ |
| :--- | :--- | :---: | :--- |
| **`一动`** | 万物在同一张相互贯通的因果网中持续变化与展开——没有“客观物理世界 + 外部笛卡尔观察小人”的二元裂缝 | **本体底盘** | 保持动词性，防止滑向“宇宙始于一颗静态第一实体”的实体论误读 |
| **`元`** | 在指定条件下刻画跨尺度的推演、干预和边界 | 各条定理模内已证，整体解释待检验 | 见[形式主干](../formal/README.md) |
| **`道`** | 在看清自锁（`齐同`）与生发（`和`）的真实地形后，自由选择不以锁死世界换取单一目标胜出，令多样生命与后来者保持敞开 | **`【立】`**<br>（零 Lean 锚点） | 彻底给“道”减负：从因果动力学里推不出价值（`独 ⊭`）；**元律可证，道须人行** |

---

## 二、变化中的哪些关系已经有了判据？

先给一条具体的变化律，才能追问哪些结构会产生。给定观察与干预，才能检验一句话在什么范围内保持准确。

[格点例](../formal/Dao/Core/Communication/RepairEvidence.lean)把这两件事接起来。单凭变化、演进与有限切面，尚未推出全部结构。

### 1. 沿四组问题查找定理
下面各条分别在自己的前提下成立。分类及其普遍性属于理论解释。详见[数学导读](KERNEL.zh.md)。

- **`P1` 观与盲**
  - 凡有限观察窗 `境`（$p : \text{里} \to \text{表}$）必然压出原像纤维 **`蕴`**；任何窗口等价缩并必不能分辨同纤维下的真值分裂（[`Observation.agreeRefutesClosedCert`](../formal/Dao/Core/Kernel/Observation.lean#L260)）。
  - 单射嵌入仍可能受周围环境的回写影响。[两步反例](../formal/Dao/Core/Structure/GroupFactorization.lean#L594)与[回读隔离的充分条件](../formal/Dao/Core/Structure/GroupFactorization.lean#L523)给出两种情形。许可干预何时能在摘要上实现，见[干预判据](../formal/Dao/Core/Structure/SurgicalIntervention.lean#L136)。
  - 给定读数的截面，宏观命运和一步转移能由读数一致决定，当且仅当每个原像在这两项上都不分裂。见 [ScaleUnit.ziCoherenceIffYunNoSplit](../formal/Dao/Core/Structure/ZiOperator.lean)。
- **`P2` 存与耗（非平衡存续、Zeno 陷阱与转向死线）：**
  - 安全存续域收束为守护下的最大不动点 **`Gfp`**（[`Persistence.neutralPairGfpViability`](../formal/Dao/Core/Dissipation/OrderedScale.lean)）与有序加性耗散标尺 `OrderedScale`（`耗不逾补`）；而只有在离散单位或一致正步耗下界下，无补消耗才必然有限步枯竭——连续二进标尺上存在步步消耗却永不归零的 Zeno $2^{-(t+1)}$ 反例（[`ScaleUnit.zenoDyadicDrawInfiniteRunWitness`](../formal/Dao/Core/Structure/ZiOperator.lean)）。
  - 在定量层，经典概率总变差收缩与量子通道迹距离收缩（DPI），在态对与零外部补给（`supply = 0`）的窄带上与 Willems 耗散系统严格双向等价（[`Operational.pairDissipativeIffNonExpansive`](../formal/Dao/Analysis/Geometry/WillemsDissipative.lean)）；一旦需要抵抗内在消耗以维持活态，就必须跨越零补给边界并计入转向滞后死线（[`Persistence.lateMarginBreach`](../formal/Dao/Core/Dissipation/Deadlines.lean)）。
- **`P3` 合与阻（不可单标量压扁、环戾与漂移半径）：**
  - 四行零公理反排序定理证明，交叉生存语境绝不可无损压成单一标量全序（[`Composition.totalRefutesCrossedRelations`](../formal/Dao/Core/Structure/OrderAndCycles.lean)——“和而不流”的数学底盘）。
  - 局部无矛盾（`PairwiseOverlapConsistent`）的覆境拼合在一起，仍可能因全局和乐扭结而不存在整体截面（[`CoproductAndCovering.coverTwistHolonomyRefutesGlue`](../formal/Dao/Core/Structure/CoveringAndGluing.lean) 与 [`ScaleUnit.twistHolonomyRefutesGlobalSection`](../formal/Dao/Core/Structure/HorizonAtlas.lean)）；而在随机 `ε`-商下，$T$ 步漂移受控于 $T\cdot\varepsilon$，按 $1+\eta$ 折减的单步 e 值，其期望对数增长 $\mu - \log(1+\eta)$ 在临界半径 $\eta^* = e^\mu - 1$ 处变号（[`QuantitativeLift.concreteEtaStarPhaseWitness`](../formal/Dao/Analysis/Quotients/QuantitativeLift.lean#L1514)）。
- **`P4` 展与开**
  - 给定相应的无不动点条件，[对角论证](../formal/Dao/Core/Kernel/Openness.lean#L63)构造出一个原读数族表达不了的区别。另有[不可径行放行的判据](../formal/Dao/Core/Kernel/Openness.lean#L245)，前提是当前处境与一个不安全的处境仍无法分开。
  - [有限推演的具体样本](../formal/Dao/Core/Structure/HorizonAtlas.lean)验证在给定预算内进入、推演与回滚的若干性质。推演能力的形成仍待解释。

### 2. 以量子因果梳检视早期分类
[早期推演](design/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md)提出如下分组。
1. **三组结构（论证）**
   - **I · 因果过程与梳基**（`域 · 化/映 · 境 · 合/分/覆 + 动 · 施`）；
   - **II · 纤维态–效对偶与余归纳标尺**（`同 · 非 · 凡 · 有 + 迭 · 量`，其中对象级可自由复制的对角 `Δ` 与笛卡尔等同并非宇宙最底层原初物，而是沿 `CPTP → CommCPTP → Stoch → Det → C₀` 在退相干与交换限制下**经典涌现**的结构）；
   - **III · 外部四壁边界分级 `Gr_格`**（`称 · 愿` + 四壁 `理 · 验 · 愿 · 闻`）。
2. **两道永久防火墙竟然是 `P1` 同一几何的两个特例：**
   - **有限记录的适用范围（验 ⊭）**　给定容许的轨迹类，若有两条轨迹前缀相同而安全性相反，任何不误报的前缀警报都会放过其中的坏轨。若没有这种分裂，且安全性对双重否定稳定，则存在精确的命题判据。见 [FiniteLog.exactRange](../formal/Dao/Core/Kernel/FiniteLog.lean#L143)。现实是否满足这些条件，需要另行查验。
   - **律义之界（`独 ⊭`，[`Boundaries.ParamIndep.notEntails`](../formal/Dao/Core/Kernel/Boundaries.lean#L164)）：** 对评价参数不变的动力学律，永不蕴含“应当如何选择”的规范立场。

---

## 三、阶段成果与开放问题

以下保留这一阶段的成果与四个未决问题。工具通过核验，还要继续追问结构、读者和规则怎样形成。

| 板块 | 当前真实水位 | 代表锚点 |
| :--- | :--- | :--- |
| **1. 形式「元」主干** | **`[模内已证]` 分层实现：** 四阶无环主干（`Dao.Core` 零逻辑公理 `Init`-only → `Dao.Analysis` Mathlib → `Dao.Learning` → `Dao.Alignment`）与架构纯度门禁全绿 | [`formal/README.md`](../formal/README.md)<br>[`check_architecture.py`](../formal/scripts/check_architecture.py) |
| **2. 自证活文与日常敞镜** | **`[实测]` 工具可运行：** 纯无括号自举编译器（`stage1 == stage2 == stage3`）、双微核互验、`0` 导入/`0` 浮点 WASM 与纯标准库 `mirror/`（CLI / Web / MCP）全线跑通 | [`wen/web/README.md`](../wen/web/README.md)<br>[`mirror/README.md`](../mirror/README.md) |
| **3. 开源模型与智能体碰撞** | **`[实测]` 诚实立壁：** 五大开源权重 LLM 家族（`36` 检查点）、真机 LoRA RL、多轮工具智能体与对抗改写全部预注册公开，含 `DEFEATED` 败绩在内无一掩饰 | [`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md)<br>[`LIVING-SEED.zh.md`](LIVING-SEED.zh.md) |
| **4. 地图上 4 块真实缺口** | **明确敞开，绝不粉饰为已解决：** | 见下方四项明细 |

### 地图上尚未完成的 4 块真实缺口
1. **新的结构怎样出现（开放）** 目前使用给定的状态和操作。一个系统怎样形成自己的表示和新操作，又怎样把它们带到未遇过的处境，仍需构造。
2. **物理起源与无主制度自举（`[开放]`）：** 高维 Hilbert 空间为何同时涌现极低初态熵与 `(3+1)`D 局域时空切分（目前仅证得条件性窄窗）、连续热力学下首枚活 `子` 的充要门槛、以及冷酷多极博弈中“带牙护界制度”如何白手自举，仍在基础科学深水区。
3. **自由自然语义与非线性对抗墙（`[实测]` 败绩）：** 一旦落入结构化核，`16/16` 越权写劫持与数值篡改被干净拦住；但面对**自由散文改写（`20/20` 漏过）**、**混合语义哨兵误报（`20.83%`，`DEFEATED`）**、**强模型非线性藏拙**与**线性擦除撞击能力底线**，活语言无损进入 `元` 结构的桥梁仍在持续演化中。
4. **外部真人实地检验（`[开放]`）：** 形式证明与机器测试已跑通，但面向未经作者引导的外部真实人类的独立理解与日常使用检验，目前真实样本为 `0`。2026-12-22 起真人试验不做，这一项仍未经检验；[机检遥测](../empirical/mirror/machine-check-log-v1/RESULTS.md)不测人类理解，不能代替它。

> 形式化证明的范围由实际陈述决定。研究取向和现实适用性分别交代。

---

## 四、对外精准表达与 60 秒本地自证

### 1. 两套可直接使用的对外口头表达
- **简述**
  > 同一条变化规律能产生看起来始终相同、受损后命运却不同的结构。我们研究哪些区别决定了恢复，又有哪些区别必须被身在其中的人看见、说清并用于行动。
- **数学与对齐**
  > 在确定性系统中，两个状态对全部允许的有限操作串同答，恰好构成同步演化下最大的同答不变量。当系统能修改自己的评价方式时，我们还要查明改变后的环境是否容许下一次纠错。谁应有权修订目标和拒绝行动，需要公开讨论。

### 2. 60 秒本地自证（纯离线、零联网）
```bash
# 1. 静态校验：8 入口洁净布局、零公理架构纯度、全部链接与防火墙
python3 -B -O wen/scripts/cutover_verify.py --static-only

# 2. 体验日常敞镜（纯 Python 标准库零构建）
python3 -B -O -m mirror demo

# 3. 检查形式主干四阶无环架构与 THEWAY.md 零锚点防火墙
python3 -B -O formal/scripts/check_architecture.py
```
