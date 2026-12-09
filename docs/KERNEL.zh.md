# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>

[English](KERNEL.md) · [首页](../README.md) · **形式数学核** · 经纬活镜 (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`) · 内核模块总索引 (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`) · 对齐基础 (`archive/v1-final:theories/becoming/ALIGNMENT-FOUNDATION.zh.md`) · 人工审计指南 (`archive/v1-final:theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md`) · [检验](../empirical/TESTS.zh.md)

*本版落后于英文版：它依 2026 年 12 月 9 日的[英文版](KERNEL.md)译出，英文版此后有改动，本版尚未随之修订；有出入处，以英文版为准。*

*一动四柱版（2026 年 12 月 7 日，约 15–20 分钟读完；与 经纬活镜 LIVING-LENSES.zh.md (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`) 对齐）。完整定理清单、模块扇入排行与减法账本已拆入机器生成的 KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)，历史原文完整归档于 KERNEL-2026-12-07.zh.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.zh.md`)。*

> **什么经得起连续组合与尺度切换？摘要抹平差异时哪里会失明？警报必须多快到达才来得及转向？**

把两步过程接在一起，只要每步都不放大两个输入的间距，合起来同样不会放大——这条规律只需要 `≤` 的传递性。进一步落到有限经典分布与有限维量子信道，保正与保迹即推出总变差距离和迹距离不增（`Kernel.Enriched`、`OperationalSpace.Base` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean`)）。换用宏观商空间时，只要微观步皆可投影且宏观路径可从每个代表元提升，开放未来可达性（`AG EF`）就在双尺度上严格一致。

| 数学分层 | Lean 入口 / 包 | 公理配置 | 核心职能（动态计数见 KERNEL-INDEX (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)） |
|---|---|---|---|
| **关系素核**（`⊢₀`） | `Becoming.Kernel.*` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean`) | **`0` 公理**（仅 `Init`） | 模态闭包与 `Gfp`、耗散平衡、纤维分裂、`not_entails`、对角化、有限计数 |
| **操作算核**（`⊢_op`） | `OperationalSpace` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean`) | 标准 `3` 公理（`Mathlib`） | 无矩阵基范空间、`SimplexBase`、Willems 小增益、对偶锥、量子混态不可广播 |
| **构造法层**（`构`） | `ConstructiveSynthesis` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean`) | 支柱 3 **`0` 公理**；其余标准 `3` 公理 | 横贯 `P1`–`P4` 的正交构策面：部分观测综合、无主 APS 均衡、`AG EF` 反射时钟、Ville 与 Wald–Chernoff 界 |

---

<a id="核是带着跨区域案例的诸定律"></a>
<a id="1-最小双核架构"></a>
## 1. 一动生四柱，配正交构策面

全仓数学核都从**同一根张力（`一动`）**自然展开：**有限立界**（*成物·成类·成象·成我*）↔ **无尽因果缘网**（*流·续·外缘·他者*）。一条定律只有在不同领域被反复调用、且不能退化成另一条规律的特例时，才留入经轴主干；各学科/跨文化情境工具箱则挂在开放的纬轴（经纬活镜 (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`)），其余派生推论与具体模块详情收归 KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)。经轴共收敛为 **四条正交母柱（`P1`–`P4`）** 并配一条横贯四柱的 **正交构策面（`ConstructiveSynthesis`）**：

<a id="11-core-kernel-i--十原子-0-公理关系与组合基底becomingkernel"></a>
<a id="quotient-blindness"></a>
1. **柱一（`P1`）· 观与盲（`Becoming.Kernel.Modal`、`Becoming.Soundness`、`Becoming.ClosedCapture`、`Becoming.RuleCapture`）：**
   凡摘要所合并的两个状态，经此摘要所作的任何判别都相同（`merged_reads_alike` 统一收束至 `respecting_reads_alike`）；商转移函数性等价于步进保持商等价（`quotRel_functional_iff` 接通 `GrammarLaws.«像定后当且仅当同行»`），而由截面支撑的约化律 `Q → A → Q` 存在**当且仅当**一步转移保持 `q`-纤维一致（`realized_quotient_exists_iff` 接通 `Laws.ProjectedLaws.reduced_law_exists_iff`）。只要存在关系不可分辨却性质相异的一对见证，即同时证伪一切封闭证书的“兼顾可靠与完备”（`agree_refutes_closed_cert`）；而在存在权衡余地（`room`）时，随所耦合者递增之序的每个最优解，都让每个未耦合条件处在任一可选结果所留的最低处（`Optimum`）。将同一套 `Closed.cannot_entail` 几何落到“时间前缀纤维”（`FinitePrefixFirewall`）与“评价参数纤维”（`ParamIndep.cannot_entail`），即得出第二节的两道不可推边界（`验 ⊭` 与 `独 ⊭`）。进一步，在三条清晰前提下——选择不压低既得份额、更高份额不弱化既偏规则、更高规则仍偏好同一份额——自重设规则构成闭不变集（`turn_locked`），一旦锁入即步步维持，不管外界未读损失增长到多大（`locked_stays`），唯开放噪声与跨信道扰动才能打穿这层闭锁。

<a id="dissipative-open"></a>
<a id="12-core-kernel-ii--操作基范空间与统一周期表operationalspace"></a>
2. **柱二（`P2`）· 存与耗（`Becoming.Kernel.Modal`、`Becoming.Viability`、`Becoming.Kernel.PredicateIteration`、`Becoming.Kernel.DissipativeOpen`、`Becoming.Continuation`、`Becoming.Amounts`、`Becoming.Kernel.FiniteCounting`、`OperationalSpace`、`ProbabilityCore`）：**
   $$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x).$$
   在一步关系 `R` 下封闭的谓词必沿可达闭包的每一步保持（`closed_iff_postFixed`）。Knaster–Tarski `Gfp` 不需假设有限状态或迭代收敛，直接刻画守卫内最大安全域（`gfp_step_viability` 统一收束至 `Kernel.Modal.gfp_step_viability_iff_cert`），把存续核、控制核（`ObservedControl`）与有限列表迭代（`PredicateIteration.iter_largest`、`Iteration.iter_iff_stages`）统归于一体；对偶最小不动点 `Lfp (Box R)` 直接确立全局不再现（`lfp_box_nonrecurrent`、`lfp_box_closure_nonrecurrent` 支撑 `Amounts.rests`），双载体时间归纳统一收束于 `Frame.runs_related` 与 `Flow.levelRun`。在无需减法与负数的可消去预序加法标度（`OrderedScale`，`Amounts.toOrderedScale` 直接下沉至 `Kernel.DissipativeOpen`）上，满足 `storage x' + supply ≤ storage x + draw` 的开放组件在成对中性（`draw ≤ supply`）时维持子水平不变（`neutral_pair_invariant`）、跨区间望远镜求和（`nat_stretch_balance` 收束至 `stretch_paired_le`、`OrderedScale.sum_le`）、经 `orderedScale_times_lfp` 刻画有限预算耗竭（`Amounts.falls_end`），并随环路耦合保持不变量（`cyclic_pair_dissipative_invariant`）；当多方共取而整体净亏损、只有存量仍在门槛 `m` 之上才活跃时，所有依赖 `m` 的形成必在有限步内停止（`Flow.family_deficit_while_met_ends`）。有向拟度量（`QuasiDist`）、非扩张收缩（`IsScaleDPI`）与松弛模拟 `VSimulation` 经同一套树归纳（`SealTree.gain_le`）把安全余裕传过链式、并行与嵌套封装；`OperationalSpace`（`DPIAsDissipation`、`OperationalSpace.Base`）证明正保迹线性映射在概率单形（总变差）与量子信道（迹距离）上的普适收缩——等价于状态对上的零供给 Willems 耗散——并接通 KL/Donsker–Varadhan（`ProbabilityCore`）与 Willems 小增益；而下沉至 `Kernel.FiniteCounting` 的转折死线结构（`CutAt`、`NoReturnAt`、`reserve_margin_viable_iff`、`late_margin_breach`）全程 `[]` 公理刻画何时转向尚来得及。*（注：无死锁进展性由正交构策面的 `PartialObs.AdmissibleAct` 另行约束。）*

<a id="13-跨尺度的组合"></a>
3. **柱三（`P3`）· 合与阻（`Becoming.Kernel.Enriched`、`Becoming.Kernel.FiniteCounting`、`Becoming.LinearGluing`、`CrossScaleUnification`、`MultiObserverNoGo`）：**
   `Kernel.Enriched` 的四行反排序母定理（`total_refutes_crossed_relations`）证死交叉语境绝不可无损压成单一标量全序（奠定 **`和而不流`** 之数学底），并由 `BoundedRankChain.stabilizes_within_slack` 界定有界秩稳定步数。Euclid/Bézout 算法、鸽笼原理、`(2, 3)` 相位碰撞定理（`no_two_three_collision`、`coprime_phase_hits_overlap_from`、`FiniteCycles.hasPredecessors_iff_reached_from_cycle`）、线性/奇偶粘合阻障（`LinearGluing`）、多观察者 No-Go（`MultiObserverNoGo`）与跨尺度窗序提升（`CrossScaleUnification`），精准刻画局域皆安之组分何以在全局互相阻挫、甚至并发共毁。

4. **柱四（`P4`）· 展与开（`Becoming.Kernel.Diagonal`、`Becoming.OpenOntology`）：**
   Lawvere 笛卡尔对角化（`gap_unsaid`、`claims_incomplete`）刻画系统内部自指全图断言的必然遗漏；其构造性展开序列（`Unfolds`，桥接至 `GrammarLaws.«延»`）证明有限词表与静态地图必不断涌出未言之缝（`OPEN_LOCUS`），唯保持外部残差敞开与载体升维方得持续生成。

5. **正交构策面（`ConstructiveSynthesis` — 横贯 `P1`–`P4` 的七支柱构造性综合）：**
   构策面不是并列于四柱之外的独立规律，而是把四柱边界转化为可执行策略的工具总纲：（1）有限部分观测综合（含 `PartialObs.AdmissibleAct`）；（2）无执宰 APS 自协均衡；（3）零公理 `AG EF` 反射时钟切换（`SeamLoop`）；（4）Ville 随时鞅审计；（5）Hoeffding–Azuma 尾界；（6）Wald–Chernoff 主动探针下界；（7）非平稳 SGD 遗忘-窗口权衡。

---

## 2. 两道已证不可推边界（`⊭`）

<a id="param-indep-not-entails"></a>
在数学证明上，以下两界皆是 **柱一 `P1`（`Closed.cannot_entail`）** 分别在时间前缀纤维与评价参数纤维上的直接推论；而在认识论与伦理护栏上，二者居全仓最高置顶位置：

1. **模世之界（`验 ⊭`，`FinitePrefixFirewall` / 规则 2）：** 有限观察只能证伪已见违例或维持 `UNDECIDED`，永不能替现实系统签发“永恒安全证书”。任何定理应用于现实时，前提匹配本身仍属可证伪假设。
2. **律义之界（`独 ⊭`，`ParamIndep.cannot_entail`）：** 不随评价参数变化的动力学律，只要在某处成立且同一动力学下存在反参数使规范目标失败，就永不蕴涵该规范目标。规范立向（**生生**，[`THEWAY.md`](../THEWAY.md)）与动力学公开并列、硬锁零 `lean_anchors`。

---

## 3. 四条直击人心的反例与真实失败墙

1. **只看报表分不出死活（`Optimum` / 两湖渔场）：** 两湖存量同为 60 吨、配额同为 50 吨、渔获完全相同，但甲湖贻贝床存活而乙湖在 `< 70` 吨处死去（实跑：`python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`）。
2. **门控前提不可省（`WhatLasts.renewed_without_gating`）：** 只要有一个自己不需该条件却仍供给的更新者，哪怕满足其余全部前提，流也能在偶数步反复回弹，证实 `DrawGate` 门控前提严格紧致。
3. **双钟赛跑 6 单位见证（`SeamLoop.sharedFacadePlant`）：** 在初值 6、每步耗 2、底线 1 的系统上，读储备监视器第 1 步安全切换，所有仅观表象的可靠监视器在第 3 步集体归零崩塌（SeamLoop.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean`)）。
4. **真实神经网络与开源权重 LLM 失灵边界（`WE1-PNG` & `EX2–EX9`）：** 对齐护轨可在闭环与自奖 LoRA 下保住 `0/30` 崩塌与 `1.0` 效用（`EX2`），但 `10` 步动作滞后和 `96%` 探针混叠各自 `30/30` 击穿护轨，且 `EX3`/`EX5` 实测撞上**非线性语义墙**（`EX5` 线性 gap 0.1292 无法隔离权重级 sandbagging）。全部败绩留存于 [`TESTS.zh.md`](../empirical/TESTS.zh.md)。

---

## 4. 走向可运行护轨与完整索引

- **零依赖 WASM 与中文语义接口**：无导入 `wasm32` 内核（`daoli-kernel` v1.1 零公理校验、`daoli-smt`、`daoli-cgg` `Op 14`/`Op 15` 四态中文解析器，严格保留 `OPEN_LOCUS` 未知词）支撑 `tools/daoli.py` (`archive/v1-final:tools/daoli.py`) 与 ALIGNMENT-FOUNDATION.zh.md (`archive/v1-final:theories/becoming/ALIGNMENT-FOUNDATION.zh.md`)。
- **10 秒上手检验**：`python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`
- **完整索引与历史归档**：
  - 经纬活镜（一动四柱 × 139 活跃扩展域实扫工具箱）：**LIVING-LENSES.zh.md (`archive/v1-final:theories/becoming/LIVING-LENSES.zh.md`)**
  - 全量 `Becoming.*` 逻辑分层、扇入榜与待折叠清单：**KERNEL-INDEX.md (`archive/v1-final:theories/becoming/results/KERNEL-INDEX.md`)**
  - 三层分级 825 条结果登记（792 项已核验）：**RESULTS.md (`archive/v1-final:RESULTS.md`)** · 理论关联图：**THEORY-GRAPH.zh.md (`archive/v1-final:theories/becoming/results/THEORY-GRAPH.zh.md`)**
  - 2026 年 12 月 7 日瘦身前全文完整归档：**history/KERNEL-2026-12-07.zh.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.zh.md`)**
