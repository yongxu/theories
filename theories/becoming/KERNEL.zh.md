# 形式数学核

<a id="形式数学最小核最小双核与建设性综合层"></a>

[English](KERNEL.md) · [首页](../../README.zh.md) · **形式数学核** · [内核模块总索引](results/KERNEL-INDEX.md) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [人工审计指南](topics/HUMAN-AUDIT-GUIDE.zh.md) · [检验](../../TESTS.zh.md)

*精简母结构版（2026 年 12 月 7 日，约 15–20 分钟读完）。完整定理清单、模块扇入排行与减法账本已拆入机器生成的 [KERNEL-INDEX.md](results/KERNEL-INDEX.md)，历史原文完整归档于 [KERNEL-2026-12-07.zh.md](history/KERNEL-2026-12-07.zh.md)。*

> **什么经得起连续组合与尺度切换？摘要抹平差异时哪里会失明？警报必须多快到达才来得及转向？**

把两步过程接在一起，只要每步都不放大两个输入的间距，合起来同样不会放大——这条规律只需要 `≤` 的传递性。进一步落到有限经典分布与有限维量子信道，保正与保迹即推出总变差距离和迹距离不增（`Kernel.Enriched`、[`OperationalSpace.Base`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)）。换用宏观商空间时，只要微观步皆可投影且宏观路径可从每个代表元提升，开放未来可达性（`AG EF`）就在双尺度上严格一致。

| 数学分层 | Lean 入口 / 包 | 公理配置 | 核心职能（动态计数见 [KERNEL-INDEX](results/KERNEL-INDEX.md)） |
|---|---|---|---|
| **关系素核**（`⊢₀`） | [`Becoming.Kernel.*`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean) | **`0` 公理**（仅 `Init`） | 模态闭包与 `Gfp`、耗散平衡、纤维分裂、`not_entails`、对角化、有限计数 |
| **操作算核**（`⊢_op`） | [`OperationalSpace`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean) | 标准 `3` 公理（`Mathlib`） | 无矩阵基范空间、`SimplexBase`、Willems 小增益、对偶锥、量子混态不可广播 |
| **构造法层**（`构`） | [`ConstructiveSynthesis`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean) | 支柱 3 **`0` 公理**；其余标准 `3` 公理 | 部分观测综合、无主 APS 均衡、`AG EF` 反射时钟、Ville 与 Wald–Chernoff 界 |

---

<a id="核是带着跨区域案例的诸定律"></a>
<a id="1-最小双核架构"></a>
## 1. 七大核心母结构

一条定律只有在不同领域被反复调用、且自身不能退化成另一条核心定律的特例时，才保留在主干里。其余派生推论与具体模块详情一律收归 [KERNEL-INDEX.md](results/KERNEL-INDEX.md)，此处只立七根主骨：

<a id="11-core-kernel-i--十原子-0-公理关系与组合基底becomingkernel"></a>
<a id="quotient-blindness"></a>
1. **沿所及存续与最大不动点 `Gfp`（`Becoming.Kernel.Modal`、`Becoming.Viability`、`Becoming.Kernel.PredicateIteration`）：**
   $$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x).$$
   在一步关系 `R` 下封闭的谓词必沿可达闭包的每一步保持（`closed_iff_postFixed`）。Knaster–Tarski `Gfp` 不需假设有限状态或迭代收敛，直接刻画守卫内最大安全域（`gfp_step_viability` 统一收束至 `Kernel.Modal.gfp_step_viability_iff_cert`），把存续核、控制核（`ObservedControl`）与有限列表迭代（`PredicateIteration.iter_largest`、`Iteration.iter_iff_stages`）统归于一体；对偶最小不动点 `Lfp (Box R)` 直接确立全局不再现（`lfp_box_nonrecurrent`、`lfp_box_closure_nonrecurrent` 支撑 `Amounts.rests`），双载体时间归纳统一收束于 `Frame.runs_related` 与 `Flow.levelRun`。*（注：无死锁进展性由第 7 项 `AdmissibleAct` 另行约束。）*

<a id="dissipative-open"></a>
2. **预序加法平衡与一族透支耗竭（`Becoming.Kernel.DissipativeOpen`、`Becoming.Continuation`、`Becoming.Amounts`）：**
   在无需减法与负数的可消去预序加法标度（`OrderedScale`，`Amounts.toOrderedScale` 直接下沉至 `Kernel.DissipativeOpen`）上，满足 `storage x' + supply ≤ storage x + draw` 的开放组件在成对中性（`draw ≤ supply`）时维持子水平不变（`neutral_pair_invariant`）、跨区间望远镜求和（`nat_stretch_balance` 收束至 `stretch_paired_le`、`OrderedScale.sum_le`）、经 `orderedScale_times_lfp` 刻画有限预算耗竭（`Amounts.falls_end`），并随环路耦合保持不变量（`cyclic_pair_dissipative_invariant`）。当多方共取而整体净亏损、只有存量仍在门槛 `m` 之上才活跃时，所有依赖 `m` 的形成必在有限步内停止（`Flow.family_deficit_while_met_ends`）。

3. **摘要盲区与纤维分裂（`Becoming.Kernel.Modal`、`Becoming.Soundness`）：**
   仅凭摘要读取者无法区分摘要所合并的两个状态（`merged_reads_alike` 统一收束至 `respecting_reads_alike`）；商转移函数性等价于步进保持商等价（`quotRel_functional_iff` 接通 `GrammarLaws.«像定后当且仅当同行»`），而由截面支撑的约化律 `Q → A → Q` 存在**当且仅当**一步转移保持 `q`-纤维一致（`realized_quotient_exists_iff` 接通 `Laws.ProjectedLaws.reduced_law_exists_iff`）。只要存在关系不可分辨却性质相异的一对见证，即同时证伪一切封闭证书的“兼顾可靠与完备”（`agree_refutes_closed_cert`）。而在存在权衡余地（`room`）时，沿可见信号递增的最优解会把所有未耦合条件压到允许下限（`Optimum`）。

4. **自盲吸锁（`Becoming.ClosedCapture`、`Becoming.RuleCapture`）：**
   在三条清晰前提下——选择不压低既得份额、更高份额不弱化既偏规则、更高规则仍偏好同一份额——自重设规则构成闭不变集（`turn_locked`），一旦锁入即步步维持，不管外界未读损失增长到多大（`locked_stays`）。开放噪声与跨信道扰动才能打穿这层闭锁。

<a id="12-core-kernel-ii--操作基范空间与统一周期表operationalspace"></a>
<a id="13-跨尺度的组合"></a>
5. **富化数据压缩、操作算核与跨尺度组合（`Becoming.Kernel.Enriched`、`OperationalSpace`、`CrossScaleUnification`）：**
   有向拟度量（`QuasiDist`）、非扩张收缩（`IsScaleDPI`）与松弛模拟 `VSimulation` 经同一套树归纳（`SealTree.gain_le`）把安全余裕传过链式、并行与嵌套封装。`OperationalSpace` 证明正保迹线性映射在概率单形（总变差）与量子信道（迹距离）上的普适收缩，接通 KL/Donsker–Varadhan、Willems 小增益与多观察者 No-Go（`MultiObserverNoGo`）；`Enriched` 的四行反排序母定理（`total_refutes_crossed_relations`）与有界秩稳定（`BoundedRankChain`）刻画跨语境不可兼得极限。

6. **对角化开放展开与无公理有限计数（`Becoming.Kernel.Diagonal`、`Becoming.Kernel.FiniteCounting`）：**
   Lawvere 笛卡尔对角化（`gap_unsaid`、`claims_incomplete`）刻画系统内部自指断言的必然遗漏；`Unfolds`（桥接至 `GrammarLaws.«延»`）构造永不闭合的展开序列。Euclid/Bézout 算法、鸽笼原理、`(2, 3)` 相位碰撞定理（`coprime_phase_hits_overlap_from`、`FiniteCycles.hasPredecessors_iff_reached_from_cycle`）与下沉至 `Kernel.FiniteCounting` 的转折死线结构（`CutAt`、`NoReturnAt`、`reserve_margin_viable_iff`、`late_margin_breach`）全程 `[]` 公理刻画有限重现、节律冲突与不可逆死线窗口。

7. **七支柱构造性综合（`ConstructiveSynthesis`）：**
   将动力学规律落地为可构造策略：（1）部分观测综合；（2）无执宰 APS 协同；（3）零公理 `AG EF` 反射时钟切换（`SeamLoop`）；（4）Ville 随时鞅审计；（5）Hoeffding–Azuma；（6）Wald–Chernoff 探针下界；（7）非平稳 SGD 遗忘-窗口权衡。

---

## 2. 两道已证不可推边界（`⊭`）

<a id="param-indep-not-entails"></a>
1. **模世之界（`验 ⊭`，`FinitePrefixFirewall` / 规则 2）：** 有限观察只能证伪已见违例或维持 `UNDECIDED`，永不能替现实系统签发“永恒安全证书”。任何定理应用于现实时，前提匹配本身仍属可证伪假设。
2. **律义之界（`独 ⊭`，`ParamIndep.cannot_entail`）：** 不随评价参数变化的动力学律，只要在某处成立且同一动力学下存在反参数使规范目标失败，就永不蕴涵该规范目标。规范立向（**生生**，[`THEWAY.md`](../../THEWAY.md)）与动力学公开并列、硬锁零 `lean_anchors`。

---

## 3. 四条直击人心的反例与真实失败墙

1. **只看报表分不出死活（`Optimum` / 两湖渔场）：** 两湖存量同为 60 吨、配额同为 50 吨、渔获完全相同，但甲湖贻贝床存活而乙湖在 `< 70` 吨处死去（实跑：`python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`）。
2. **门控前提不可省（`WhatLasts.renewed_without_gating`）：** 只要有一个自己不需该条件却仍供给的更新者，哪怕满足其余全部前提，流也能在偶数步反复回弹，证实 `DrawGate` 门控前提严格紧致。
3. **双钟赛跑 6 单位见证（`SeamLoop.sharedFacadePlant`）：** 在初值 6、每步耗 2、底线 1 的系统上，读储备监视器第 1 步安全切换，所有仅观表象的可靠监视器在第 3 步集体归零崩塌（[SeamLoop.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L830-L888)）。
4. **真实神经网络与开源权重 LLM 失灵边界（`WE1-PNG` & `EX2–EX9`）：** 对齐护轨可在闭环与自奖 LoRA 下保住 `0/30` 崩塌与 `1.0` 效用（`EX2`），但 `10` 步动作滞后和 `96%` 探针混叠各自 `30/30` 击穿护轨，且 `EX3`/`EX5` 实测撞上**非线性语义墙**（`EX5` 线性 gap 0.1292 无法隔离权重级 sandbagging）。全部败绩留存于 [`TESTS.zh.md`](../../TESTS.zh.md)。

---

## 4. 走向可运行护轨与完整索引

- **零依赖 WASM 与中文语义接口**：无导入 `wasm32` 内核（`daoli-kernel` v1.1 零公理校验、`daoli-smt`、`daoli-cgg` `Op 14`/`Op 15` 四态中文解析器，严格保留 `OPEN_LOCUS` 未知词）支撑 [`tools/daoli.py`](../../tools/daoli.py) 与 [ALIGNMENT-FOUNDATION.zh.md](ALIGNMENT-FOUNDATION.zh.md)。
- **10 秒上手检验**：`python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`
- **完整索引与历史归档**：
  - 全量 `Becoming.*` 逻辑分层、扇入榜与待折叠清单：**[KERNEL-INDEX.md](results/KERNEL-INDEX.md)**
  - 三层分级 798 条结果登记：**[RESULTS.md](../../RESULTS.md)** · 理论关联图：**[THEORY-GRAPH.zh.md](results/THEORY-GRAPH.zh.md)**
  - 2026 年 12 月 7 日瘦身前全文完整归档：**[history/KERNEL-2026-12-07.zh.md](history/KERNEL-2026-12-07.zh.md)**
