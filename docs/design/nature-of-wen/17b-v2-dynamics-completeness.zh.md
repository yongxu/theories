# Blueprint v2 动力学完备性与整体自洽性审计（`17b`）

> **日期：** 2026-12-17  
> **审计对象：** [`16-unified-picture-and-blueprint-v2.zh.md`](16-unified-picture-and-blueprint-v2.zh.md)（下称 **v2**）与 [`12-complete-topo-dynamics.zh.md`](12-complete-topo-dynamics.zh.md)（下称 **12**）  
> **对照基线：** [`AGENTS.md`](../../../AGENTS.md)、[`DE-01`–`DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)、[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean)、[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)、[`TimeEnvelope.lean`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean)、[`MarginTransfer.lean`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean)、[`StorageEscape.lean`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean)、[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)、[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`JointKernel.lean`](../../../formal/Dao/Core/Kernel/JointKernel.lean)、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean)、[`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)、[`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)。  
> **认识论标注：** 全文严格区分 **`[已证]`**（`formal/Dao/` 零公理 `Init` 定理）、**`[实证/读码]`**（v2/12 与源码现状核查）、**`[构造/规范]`**（本审计给出的最小补全定义与协议）与 **`[可证伪边界]`**。零装饰性修辞。

---

## 零、总判：v2 的结构成败与五项动力学缺口

**整体结论：** **v2（Foundation III）在静态元范畴切割上成立，但在运行时动力学上尚不完备（Conditionally Coherent, Dynamically Incomplete）。**

`[实证/读码]` 令人意外的好消息是：完成这套动力学所需的**绝大多数零公理定理已经在 `formal/Dao/Core/` 与 `formal/Dao/Alignment/` 中现成存在**（`Unfolding.Process`、`TimeEnvelope.timedProcess`、`MarginTransfer.PaidFromMargin/FiberLift`、`StorageEscape`、`ProbeCycle.wrongSpreads`、`BrakeReview`、`TimelyObservation`）；但 **v2 文档（`16`）仍只接通了 `SerialStream.lean` 的确定性 `foldl` 骨架，导致五处动力学接口存在真实缺口：**

| 审计维度 | v2 现状与断口 | 修复本质（最小增量） | 严重度 |
|---|---|---|---|
| **1. 非确定性、资源耗散与期限** | `Synced ↔ ResetsOn`、`Continuation.Same`、`ScopedCharts` 仍沿用确定性全函数 `foldl`；`Φ` 步进模拟未拆清世界到模型 vs 模型到世界方向，且忽略推演耗费的时间与余裕。 | 升格为守卫非空关系同步、`Gfp` 时钟–预算双模拟（`BisimOp`）、带不可逆时钟/预算消耗的 `ScopedCharts`，以及按主张极性分向的带包络 `Φ` 模拟。 | **P0** |
| **2. 异步并发与迟到驳斥回执** | v2 有四态 `Cut` 与 `Post-Cut Impact Notice`，但缺 `Authorized → Submitted` 原子围栏、缺跨多步 `Cut` 的世界状态污名继承（`WorldLineage`），且 `Indeterminate` 悬空。 | 建立单序列 `ChronicleLog` + `Authorized → Submitted` 原子 CAS 围栏 + 世系污名传染 + `Indeterminate` 对账出口。 | **P0** |
| **3. 演化期间的活态迁移** | `解字 / 开维 / 凝结 / 退` 运行时如何迁移在飞 `ScopedCharts`、不可变 `UseDecl` 与异版本 `Prior₀` 握手未定。 | **StageEpoch 快照隔离**：栈内不热切；栈空按 `OpenDimExtension` + `CoverStageExpansion` + `Continuation.extensionIff` 判定留存或重开；`PriorSnapshot` 禁混代 `Cut`。 | **P1** |
| **4. `M4 (契/责)` 自身的可修正与防退化** | `M4` 作为外部静态谓词挂在系统外；`BrakeReview` 已证正门槛下旧刹车表决永不可达且可无限重触发。 | 每条 `M4` 规则转为带有限日落与递减 `reinvoke_budget` 的 `NormRecord`，并锚定于 `AirGapCut` + Fail-Closed/Sunset-Release 双底（元回归止于 1 层）。 | **P0** |
| **5. 全系统闭环图完整性** | `16` 图把 `Φ` 放错位置（插在 `World` 与 `M1` 之间），`M4` 与 `⑦ 演化` 缺回流箭头，`ScopedCharts` 缺时钟消耗箭头，`Indeterminate` 为死角。 | 修正为双层闭环拓扑，补齐 6 条缺失反馈边，并用预注册时序锁 + 外生探针输入阻断自举闭环（`DE-14`/`DE-24`）。 | **P1** |

---

## 一、超越确定性 `foldl`：非确定性、随机性、有限余裕与期限下的动力学失效与最小修复

`[实证/读码]` [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L27-L90) 使用确定性全函数 `step : S → W → S` 与 `List.foldl`；而真实过程模型 [`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L24-L37) 是非确定性关系 `Process.step : S → A → S → Prop`，现实交互还带有随机分支、单调消耗的余裕/储能（[`MarginTransfer.lean`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L185)、[`StorageEscape.lean`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean#L53-L92)）、以及严格竞争截止期限（[`TimeEnvelope.lean`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L41)、[`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L111)、[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)）。

以下逐一解剖 v2 四个构件在此处如何失效，并给出最小一般化定义。

### 1.1 `Synced ↔ ResetsOn` 的失效与最小修复

**什么会坏掉：**
1. **死锁空真（Vacuous Reset）：** 若把 `ResetsOn` 简单改写为 `∀ s t, Trace P s ws t → q t = z`，当主体因余裕不足（`m < need`）或进入无出边死态而无法走完 `ws`（`¬ Feasible P s ws`）时，全称量词**空真通过**。两个双双饿死/卡死的主体会被误判为 `Synced`。
2. **分支分裂（Nondeterministic Branching）：** 在关系过程 `P.step s a t` 下，同一 `(s, ws)` 可到达多个终点 `t₁ ≠ t₂`；若 `q t₁ ≠ q t₂`，单点重置失败。
3. **余裕不对等与「耗尽式伪同步」（Margin-Draining Sync）：** [`MarginTransfer.offsetUsedBreaches`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L165-L185) 与 [`blindSafetyLeavesOffset`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L188-L198) `[已证]` 表明：两世界即使表面读数相同（`q s = q t`），隐藏余裕可差 `δ`（`m s + δ = m t`）。走完重置词 `ws` 本身会消耗余裕（`PaidFromMargin`）与时间（`probeDelay`）：双方可能在末态读出同一个 `z`，却有一方已经触发 `m < need` 或 `deadline < remaining_action_time`（[`TimelyObservation.lateProbeRefutesCorrection`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L269-L276) `[已证]`），导致同步后**立即可用行动集已分岔**。
4. **随机性（Stochastic Kernels）：** 对随机转移核 `K : S → A → Dist S`，其支集过程 `P_supp.step s a t := K(s,a)(t) > 0` 可直接套用关系同步（要求全支集重置）；若只要求高概率重置（`Pr[q(S_T) = z] ≥ 1 - ε`），简单等号不再传递，必须把失配概率预算计入 [`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L21-L31) 的单调包络 `b(n)`。

**最小一般化定义 `[构造/规范]`：**
在带守卫（包含余裕下界与剩余期限，如 `guard s := need ≤ m s ∧ e t s ≤ b t`）的轨迹上，定义**守卫内轨迹** `TraceGuarded P guard s ws t`（`Trace P s ws t` 且沿途每个中间态均满足 `guard`），并定义：
$$\text{NonVacResetsOn}(P, q, \text{Ad}, \text{guard}, ws, z) := \big(\forall s,\; \text{Ad}(s) \to \exists t,\; \text{TraceGuarded}\ P\ \text{guard}\ s\ ws\ t\big) \;\land\; \big(\forall s\ t,\; \text{Ad}(s) \to \text{TraceGuarded}\ P\ \text{guard}\ s\ ws\ t \to q(t) = z\big)$$
$$\text{RelSynced}(P_1, P_2, q_1, q_2, \text{Ad}_1, \text{Ad}_2, \text{guard}_1, \text{guard}_2, ws) := \big(\forall i \in \{1,2\},\; \forall s_i,\; \text{Ad}_i(s_i) \to \exists t_i,\; \text{TraceGuarded}\ P_i\ \text{guard}_i\ s_i\ ws\ t_i\big) \;\land\; \big(\forall s_1\ t_1\ s_2\ t_2,\; \dots \to q_1(t_1) = q_2(t_2)\big)$$
*定理保留检验：* 当 $\text{Ad}_1, \text{Ad}_2$ 非空时，仍零公理成立 $\text{RelSynced} \iff \exists z,\; \text{NonVacResetsOn}_1(z) \land \text{NonVacResetsOn}_2(z)$；且要求 `guard` 显式覆盖后续最小行动的余裕与期限（`TimelyOK`），封死「同步完就超时/破产」。

---

### 1.2 `Continuation.Same` 的失效与最小修复

**什么会坏掉：**
1. **迹等价 ≠ 互模拟（Trace vs. Bisimulation）：** [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean#L27-L48) 的 `after` 沿 `List.foldl` 计算单态。一旦过程 `P` 变为非确定性（分支），仅要求有限词上的 `May`-可达或 `Must`-满足同答**无法保持交互式后续安全**：若 `s` 经 `a` 可跳到 `{u₁(可走 b), u₂(死锁)}` 而 `t` 经 `a` 跳到 `{u₃(可走 b, c)}`，`May`-迹等价把它们判为同答，但实际走过一步 `a` 落入 `u₂` 后，`b` 已不可行！
2. **全可用假设失效与期限截断：** `Continuation.sameStep`（[`Continuation.lean#L38-L40`](../../../formal/Dao/Core/Kernel/Continuation.lean#L38-L40)）假定对任意 `a : A`，`step s a` 均定义良好且时间/资源无穷。在 [`MarginTransfer.ringsHistoriesApart`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L328-L341) 与 [`TimeEnvelope.timedProcess`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L17-L18) 中，耗尽余裕 `m < need` 或超时 `n ≥ deadline` 会突然使动作失效（`¬ Enabled P s a`）。
3. **摘要自更新封闭性在非确定性下瓦解：** [`Continuation.lean#L75-L76`](../../../formal/Dao/Core/Kernel/Continuation.lean#L75-L76) 已注记摘要自更新需纤维在单步下封闭 `q s = q t → q (step s a) = q (step t a)`；非确定性下 `P.step s a s'` 可产生多个 `s'`，必须改由 [`JointKernel.FiberLift`](../../../formal/Dao/Core/Kernel/JointKernel.lean#L79-L80) 约束诱导的 [`observedProcess`](../../../formal/Dao/Core/Kernel/JointKernel.lean#L61-L62)。

**最小一般化定义 `[构造/规范]`：**
把 `Same` 从确定性迹测试升级为**带时钟/预算指标的过程互模拟（Timed-Budgeted Bisimulation）**——直接复用 [`Persistence.Gfp`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)（零公理 Knaster–Tarski 最大不动点）：
定义单调算子 `BisimOp P ask (K : (Nat × S) → (Nat × S) → Prop) x y`：
$$\text{BisimOp}\ P\ \text{ask}\ K\ x\ y \iff \text{ContextEq}\ \text{ask}\ x\ y \;\land\; \big(\forall a\ x',\; P_{\text{timed}}.\text{step}\ x\ a\ x' \to \exists y',\; P_{\text{timed}}.\text{step}\ y\ a\ y' \land K\ x'\ y'\big) \;\land\; \big(\text{对称反向}\big)$$
其中 $P_{\text{timed}} = \text{timedProcess}\ P$（`TimeEnvelope.lean#L17`），状态可携带余裕（或将 `guard x`、期限 `n < deadline x` 与 `Enabled` 直接编入 `ask`）。令：
$$\text{SameRel}\ P\ \text{ask}\ x\ y := \text{Gfp}\ (\text{BisimOp}\ P\ \text{ask})\ x\ y$$
- **确定性退化：** 当 $P = \text{detProcess}$ 且无时钟约束时，`SameRel` 精确退化为 [`Continuation.Same`](../../../formal/Dao/Core/Kernel/Continuation.lean#L31)（即 `BestSound (sync step)`）。
- **摘要自更新的充要门槛：** 粗摘要 `q : (Nat × S) → Q` 允许在 `observedProcess P q` 上直接推演后续，**当且仅当** `(∀ x y, q x = q y → ContextEq ask x y)` **且** [`FiberLift P q`](../../../formal/Dao/Core/Kernel/JointKernel.lean#L79-L80) 成立（对照 [`MarginTransfer.unreadIffFiberLift`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L367-L380) `[已证]`）。

---

### 1.3 `ScopedCharts` 的失效与最小修复

**什么会坏掉：**
1. **`runInner` 的确定性 `foldl`：** 无法处理认识试探中的非确定性分支与资源预算耗尽（`BudgetExhausted`）。
2. **「免费无限试探」的时间/余裕幻觉：** [`SerialStream.modalChartStep`](../../../formal/Dao/Core/Communication/SerialStream.lean#L307-L310) 让 `ScopedState` 任意推进而令 `World` 原封不动。但在竞争期限下，认识层每走一步 `inner`、每触发一次 [`ProbeCycle`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L39-L87) 式探针或分析，**物理外生时钟 $t$ 与主体能量/算力余裕 $b$ 都在单调流逝**！`push → runInner (k 步) → pop rollback` 只能还原 `Epi` 坐标，**绝不还原流逝的时钟 $t$ 与耗掉的余裕 $b$**。若把 `rollback` 误作全状态免费回退，会导致 `t + k ≥ t_dead` 时错失抢救窗口（[`Persistence.CutAt.lateTurnFails`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)、[`TimelyObservation.agencyShortfallRefutesCorrection`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L280-L287)）。
3. **带确定性 `embed : Q → S` 的 `lossyFaceSeal`：** 在非确定性过程下，强行把商值 `q` 嵌回单个代表态 `embed q` 会丢掉同纤维内别的分支后继，破坏 `FiberLift` 与 `SameRel`。

**最小一般化定义 `[构造/规范]`：**
将 `ScopedCharts` 的运行底物升级为四元组时钟–预算–双层状态 $\Sigma_{\text{clk}} := (\text{clock}: \mathbb{N}) \times (\text{agency}: \mathbb{N}) \times W \times \text{ScopedState}(\text{Epi}, F)$：
1. **外生时钟与预算单调计费：** 认识层操作 `inner / push / pop` 保持 `W` 中的决策与不可逆行动位不变（不动世界 `Cut`），**但强制执行 $(\text{clock}, \text{agency}) \mapsto (\text{clock} + \delta_{\text{op}},\; \text{agency} - c_{\text{op}})$**；在存在竞争期限的任务上，每次入栈/步进须维持 [`TimelyOK`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L101-L104) 守卫 $\text{clock} + t_{\text{min\_act}} \le \text{deadline}(w)$ 且 $c_{\text{op}} + c_{\text{min\_act}} \le \text{agency}$。
2. **精确回滚定理的诚实窄化：** `pushPopRollbackExact` 仅对 `Epi` 坐标成立；跨 `clock / agency` 坐标必须遵守与 `irrevCutEscapesRollback` 同构的单调下界：回滚后 `(clock_after ≥ clock_before, agency_after ≤ agency_before)`。
3. **非确定性 `lossyFaceSeal`：** 退栈封口不得靠无约束 `embed : Q → Epi` 挑单一态；要么直接向 `CoverSite` / `observedProcess` 交付商截面 `q` 及其 **`SameRel` + `FiberLift` 双证**，要么退回带洞 `未`（记录商投影丢失了哪些分支可达性）。

---

### 1.4 `Φ` 步进模拟（`② 步进模拟(I, J)`）的失效与最小修复

**什么会坏掉：**
1. **单向函数交换律失效：** v2 沿用的 `Bridge`（[`SerialStream.lean#L110-L124`](../../../formal/Dao/Core/Communication/SerialStream.lean#L110-L124)）只检查确定性等式 `h(step₁ s w) = step₂ (h s) w`。在现实过程 `P_W` 非确定且受 [`StorageEscape`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean#L53-L92) 与 [`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L21-L31) 约束时：
   - 若只有「模型步 → 世界可走」，世界可能存在一条模型未覆盖的崩溃分支（正是 `S3-ADV-04` 漏放封闭海湾假定之外的迁出分支）；
   - 若只有「世界步 → 模型可走」，模型可能承诺一条世界根本走不通的恢复路（`OpenFuture` 空头支票，[`C09` 执行分歧](16-unified-picture-and-blueprint-v2.zh.md#L178)）。
2. **静态关系 $I \subseteq S_M \times S_W$ 忽略逐时包络与隐藏余裕偏移：** 若不把时间和余裕写进模拟关系，现实里的累加储能越界（`boundedStorageEscape`）与隐藏余裕偏移（`offsetUsedBreaches`）在单步看似相容、多步后仍会击穿模型结论。
3. **探针相干性与观测扰动（[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L39-L87)）：** [`ProbeCycle.readOdd` vs `readEven`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L78-L87) `[已证]` 表明：探针可能只在特定时钟相位（奇数步）可读，且探针本身修改后续轨道（从 `chain` 变成 `odd/even`）。`Φ` 若把 `probe` 当无副作用常数函数映射进静态 `理`，会漏掉探针副作用！

**最小一般化定义 `[构造/规范]`：**
将 `Φ` 的 `② 步进模拟` 精确拆成**带时钟/包络指标的关系模拟 `TimedSim (R : Nat → S_M → S_W → Prop)`**，按目标主张极性强制对应方向：

1. **安全/不变式主张（如 `ViabilityKernel`、生态不崩溃）——强制「世界 → 模型」过近似模拟（`Lift`）+ 包络支配：**
   $$\forall n\ s_M\ s_W\ a\ s'_W,\quad R_n(s_M, s_W) \land P_W(n).\text{step}(s_W, a, s'_W) \implies \exists s'_M,\; P_M(n).\text{step}(s_M, a, s'_M) \land R_{n+1}(s'_M, s'_W)$$
   且附带 [`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean#L21-L31) 与 [`MarginTransfer`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean#L126-L128) 资源支配不等式：
   $$\forall n\ s_M\ s_W,\quad R_n(s_M, s_W) \implies e_W(n, s_W) \le b_M(n, s_M) \;\land\; \text{need}_M(s_M) \le m_W(s_W)$$
   （对概率转移 $K_W$，未落入 $P_M$ 支集的小概率尾事件 $\varepsilon_n$ 必须显式计入累积包络 $e_W$ 的漂移项 $b_M$，绝不静默截断）。
2. **可行/恢复/执行对应主张（如 `OpenFuture`、`C09` 宿主执行保真）——额外强制「模型 → 世界」可实现模拟（`Realize`）：**
   $$\forall n\ s_M\ s_W\ a\ s'_M,\quad R_n(s_M, s_W) \land P_M(n).\text{step}(s_M, a, s'_M) \implies \text{Enabled}(P_W(n), s_W, a) \;\land\; \forall s'_W,\; P_W(n).\text{step}(s_W, a, s'_W) \to \exists s''_M,\; P_M(n).\text{step}(s_M, a, s''_M) \land R_{n+1}(s''_M, s'_W)$$
3. **探针侵入性显式记账：** 凡 [`ProbeSpec`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L97) 非无扰动（如 `ProbeCycle` 的 `-5` 触发写），必须在 $P_W$ 中显式建模为动作 $a_{\text{probe}}$ 而非透明读取函数，使探针代价、相位窗口与后续轨道变化全部进入 $R_n$ 检验。

---

## 二、异步多主体并发与迟到驳斥回执：状态转移图与防竞态协议

**原问：** 两个主体异步运行，当一条驳斥回执在**多个后续依赖 `Cut` 已先后提交并确认之后**才迟到抵达时，动态上究竟会发生什么？怎样保证零竞态条件、零静默复用过期世界状态？

### 2.1 v2 现行协议的四处并发竞态漏洞 `[实证/读码]`

对照 [`16`](16-unified-picture-and-blueprint-v2.zh.md#L115-L123) 与 [`NATIVE-WEN-BLUEPRINT §3.3`](NATIVE-WEN-BLUEPRINT.zh.md#L207-L215)，v2 的「写入主动传播 + 读取实时重算 + 四态 `Cut` + Post-Cut Impact Notice」在异步多主体下仍留有四类竞态缺口：
1. **TOCTOU 发射窗口（`Authorized → Submitted`）：** 主体 $A$ 在 epoch $e_1$ 完成 `Authorized` 并向宿主发起调用；几乎同时主体 $B$ 写入驳斥回执 $r_{\text{refute}}$（epoch $e_2$）。若无发刀前单步原子围栏，主体 $A$ 在 $r_{\text{refute}}$ 落账**之后**仍把 `Cut` 射向外部世界。
2. **链式世系静默复用（`Cut₁ → Cut₂ → Cut₃` 后的 `Cut₅`）：** 假设 `Cut₁`（依赖 `UseId₁`）把世界从 $w_0 \to w_1$，`Cut₂`（$w_1 \to w_2$）、`Cut₃`（$w_2 \to w_3$）相继 `Confirmed`。迟到回执 $r_{\text{refute}}$ 驳倒 `UseId₁`。就算把 `UseId₁` 标成 `Reopened(Refuted)`，若主体 $B$ 随后基于世界状态 $w_3$ 用**另一个表面未引用 `UseId₁` 的新 `UseId₂`** 准备 `Cut₅`，只要 `WorldState` 自身不携带继承自 $w_1 \to w_2 \to w_3$ 的依赖污名，系统就会**静默在被错误前提塑造过的世界残局上继续动刀**（正如 [`ProbeCycle.wrongTriple` / `wrongSpreads`](../../../formal/Dao/Core/Communication/ProbeCycle.lean#L143-L172) `[已证]` 所示：一次错写会在两步内触发三连坏并持续向左扩散）。
3. **在途 `Indeterminate` 幽灵转正：** `Cut₄` 在 $e_2$ 前已 `Submitted` 并卡在 `Indeterminate`。若仅对「`r_refute` 到达瞬间已 `Confirmed` 的 `Cut`」发一次 `Post-Cut Impact Notice`，那么 `Cut₄` 在 $e_3$ 迟到确认 `Confirmed` 时将漏发通告并悄悄产生未标记污染世界 $w_4$。
4. **双写 `WorldToken` 冲突：** 若仿射 `WorldToken` 仅在单机 `WIR-1` 静态检查，两异步主体在运行时仍可能针对同一父世界 `w_k` 并发提交分叉 `Cut`。

### 2.2 完整防竞态状态转移图 `[构造/规范]`

引入全局单调纪元 `seq : Nat`（只增 `ChronicleLog` 原子序）与世界世系令牌 `WorldNode(w_id, parent_cut, inherited_uses: Set UseId, taint: TaintStatus)`，其中 `TaintStatus ∈ { Clean, LockedBy(cut_id), Tainted(Set (UseId, ReceiptId)), Uncertain(cut_id) }`。

```text
                       [Prepared(w_in, deps, deadline, seq_p)]
                          │  (要求 w_in.taint == Clean 且 deps 在 seq_p 有效)
                          ▼
                       [Authorized(sig_M4, probe_ok, seq_a)]
                          │
      ┌───────────────────┴───────────────────┐
      │ (事件: 并发 r_refute 到达 / 超时)       │ (原子事务 FENCE @ seq_now:
      │  或 FENCE 任一检查失败)                 │  ① 独占锁定 w_in (仿射 CAS: Clean→LockedBy(c))
      ▼                                       │  ② now + min_exec < deadline
[Aborted_Stale | Aborted_Refuted | Expired]   │  ③ ∀u ∈ deps, RecomputeUseState(u, seq_now)==Valid
  (w_in 未消费，不触碰外部宿主)                 │  ④ ∀u ∈ w_in.inherited_uses, 未遭撤销/含 Clean 覆写)
                                              ▼
                                        [Submitted(c, w_in, deps, seq_s)]
                                          │
              ┌───────────────────────────┼───────────────────────────┐
              │ (宿主返回失败 / 无副作用)     │ (网络超时/未知)             │ (宿主确认成功)
              ▼                           ▼                           ▼
      [Failed(seq_f)]             [Indeterminate(seq_i)]      [Confirmed(w_out, seq_c)]
       · 若 w_in 依赖未变           · w_in.taint :=             · w_out.inherited_uses :=
         释放回 Clean;              Uncertain(c) (锁死下游)      w_in.inherited_uses ∪ deps
         否则转 Tainted             · 强制挂接 Reconciliation     · 重查 [seq_s..seq_c] 内是否新入
                                    · 收到延迟确认→转 Confirmed   r_refute:
                                      或 Failed                   - 无: w_out.taint := Clean
                                                                  - 有: w_out.taint := Tainted
                                                                        + 补发 ImpactNotice!
```

### 2.3 迟到驳斥回执 `r_refute` 到达 `seq_late` 时的原子级联转移

当外部或代理 $B$ 在 `seq_late` 写入经 `P0-4` 强校验通过的 `r_refute`（驳斥 `BridgePosit bp`）时，在同一原子账本事务内执行四步：
1. **重算应用态：** 所有绑定 `bp` 的 `UseId` 的派生 `UseState` 即时变为 `Reopened(Refuted, seq_late)`（依赖结论退回带洞 `未`）。
2. **拦截未发刀队列：** 所有状态为 `Prepared` / `Authorized` 且依赖该 `UseId` 的 `Cut` 立即转入 `Aborted_Refuted(seq_late)`（若正处原子 `FENCE` 则被 CAS 拦截）。
3. **追踪在途与已确认世系：**
   - 对所有已 `Confirmed` 且 `UseId ∈ c.deps ∪ c.w_out.inherited_uses` 的链式动作 `Cut₁ → Cut₂ → Cut₃`，把对应产出世界 `w₁, w₂, w₃` 及其全部可达后裔全部标记为 **`Tainted(UseId, r_refute)`**；
   - 对所有在途 `Submitted` / `Indeterminate` 且依赖 `UseId` 的 `Cut₄`，在 `c` 上挂接 `PendingRefutation(r_refute)` 标记——一旦它日后落为 `Confirmed`，立刻以 `Tainted` 出生并补发 `ImpactNotice`。
4. **发布因果链级 `Post-Cut Impact Notice`：** 沿 `Cut₁ → Cut₂ → Cut₃` DAG 一次列出每一步的执行人、当时可见依据、产生的物理世系偏移、以及当前在 `Cone⁺(w₃)` 上仍可达的补救/止损动作。

**污名解除的唯一合法路径（防永锁也防幽灵复用）：** 处于 `Tainted` 的世界节点 `w₃` **禁止作为常规 `Cut` 的输入**；唯有显式执行一次 **`ReconciliationCut`**（绑定全新有效的 `UseId_new` + 核查 `w₃` 物理现状的新探针回执 + `M4` 明确签字确认接手残局），方能铸造新的 `Clean` 世界节点 `w₄`。

---

## 三、在飞演化迁移（`演化回来` 一致性）：活 `UseDecl`、`ScopedCharts` 与 `Prior₀` 握手

**原问：** 当 `解字 / 开维 / 凝结 / 退` 改写观察拓扑 $\tau_\pi$ 或站点 $\mathcal{C}_{\text{site}}$ 时，活着的 `UseDecl`、进行中的 `ScopedCharts` 栈帧、以及跨主体 `Prior₀` 握手如何在不撕裂状态（state tearing）下完成过渡？

### 3.1 为什么不能对运行中对象做「原地热修改」？

1. 若在 `ScopedState(cur, stack)` 的 `stack ≠ []` 期间原地改写 $\tau_\pi$，外层保存的栈帧 $F$ 属旧阶段 $O_1$，内层 `cur` 属新阶段 $O_2$，弹出时将直接撕裂 [`SerialStream.pushPopRestoreExact`](../../../formal/Dao/Core/Communication/SerialStream.lean#L331-L343) 的类型与恢复契约；且按 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) `[已证]`，新阶段引入的新问题/新操作可能击穿原有 `lossyFaceSeal` 的同答等价类。
2. `UseDecl (UseId)` 在 v2 中承诺**不可变**（[`16 §3.1`](16-unified-picture-and-blueprint-v2.zh.md#L121)）。
3. 异步双主体若各自处于不同版本的 $(\tau_\pi, \mathcal{C}_{\text{site}})$，就会重现 [`SerialStream.surfaceSyncAllowsDecisionConflict`](../../../formal/Dao/Core/Communication/SerialStream.lean#L202-L205) 的假共识。

### 3.2 统一过渡规范：`StageEpoch` 读快照隔离 + 四算子迁移矩阵 `[构造/规范]`

**核心机制：** 每次成功的演化改写生成新的不可变阶段版本 `StageEpoch = k + 1`（携带从 `k → k+1` 的显式态射包 `StageMigration`），**绝不覆写运行中的 `StageEpoch = k` 实例**。三类活态对象按以下确定性矩阵迁移：

| 演化算子 | **1. 在飞 `ScopedCharts`（`stack ≠ []` vs `stack == []`）** | **2. 活 `UseDecl (UseId)` 与派生 `UseState`** | **3. 跨主体 `Prior₀` 握手** |
|---|---|---|---|
| **`解字`**<br>（还原有记录的压缩） | **`stack ≠ []`：** 锁在 `k` 直到弹空栈（或立即 `rollback` 重启）；<br>**`stack == []`：** 若溯源记录完整，按 [`decompressionRestoresLostDistinction`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L686) 展开为细态；无记录则只可降级报 `未`。 | `UseDecl` 不改；重查该 `UseId` 的 `world_target` 是否落入被解开的压缩纤维内：<br>· 若展开后出现分裂 → `UseState := Reopened(DecompressionSplit)`，须建 `UseDecl_new`；<br>· 若无分裂 → `ValidInWindow`。 | 交换 `(stage_epoch, tau_pi_digest)`。持有旧粗码本的代理按溯源映射自动升入 `k+1`；未见记录前禁止共享 `Cut`。 |
| **`开维`**<br>（`ext: OpenDimExtension O₁ O₂` + `CoverStageExpansion`） | **`stack ≠ []`：** 锁在 `k` 至弹空，禁止跨栈帧边界插入新维；<br>**`stack == []`：** 经 `ext.embedState` 迁入 $O_2$（由 [`conservativeTheoremLift`](../../../formal/Dao/Core/Kernel/Openness.lean#L438-L442) `[已证]` 保全部 $O_1$ 不变式），随后**强制执行 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) 重验**：若新维使 `cur` 的旧摘要不再保持 `SameRel`（落入 `inSplitClass == true`），挂起并要求现场运行 `probe` 填实 `ULift Bool` 坐标。 | 1. 经 [`PrecondFiber.pullback`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 保序拉回前提；<br>2. 检查 [`CoverStageExpansion`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 三票：<br>· 若 `.obstructed twist` → `UseState := Suspended(Holonomy)`；<br>· 若 `.preserved cocone` 且目标处未分裂分支（[`endogenousFiber false = PUnit`](../../../formal/Dao/Core/Kernel/Openness.lean#L602-L605)）→ 原 `UseDecl` 仍 `ValidInWindow`；<br>· 若落在分裂类 `inSplitClass == true`（生长出 `ULift Bool`）→ **`UseState := Reopened(NeedsDimProbe)`**，必须新发 `UseDecl_new` 绑定新维回执后方可再授权 `Cut`。 | 扩展 `Prior₀` 哈希为 `PriorSnapshot(stage_epoch, face_set, posit_set, tau_pi_digest, site_digest)`。<br>**异代协作规则：** 若 $A$ 在 `k+1`、$B$ 在 `k`：<br>· 若当前焦点处 `PUnit`（未分裂）→ 自动下发 `ext` 把 $B$ 升至 `k+1`；<br>· 若处于分裂类 `ULift Bool` → **禁止混代 `Cut`**，触发 `EpochDivergence` 停机，把 `probe` 与 `OpenDimCert` 同步给 $B$ 达成新 `Prior₀` 后恢复。 |
| **`凝结`**<br>（[`CompressionPoint`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L196-L214)） | **`stack ≠ []`：** 在 `k` 完成当前作用域；<br>**`stack == []`：** 凭 `encode` / `sectionMap` 无损迁移（`zeroBlackboxSound` 保输出一致，`ModularWriteIsolated` 保无跨模块写泄漏）。 | 旧 `UseDecl`（引展开态 `RootId`）继续 `ValidInWindow`；新应用鼓励绑定凝结态 `RootId_comp`（并承接其 `c_drift` 漂移监测义务）。 | 无损交换 `CompressionPoint` 的 `unfold`/`encode` 映射即可对齐，不阻塞协作（除非 `c_drift` 超出某方 `愿` 容差阈值）。 |
| **`退`**<br>（只增纪年撤出） | **`stack ≠ []`：** 若正演算的假设依赖被 `退` 的根/桥，**立即中止该认识分支（禁 `lossyFaceSeal`、禁升格 `Cut`，仅允许 `rollback` 丢弃）**。 | `UseState` 单调迁为 `Retired(epoch, heir)` 或 `Reopened(Refuted)`；永久保留反例锚点阻断跨会话复活（`DE-18`）。 | $A$ 升至 `k+1` 后立即向仍在 `k` 的 $B$ 推送 `RetirementNotice`；$B$ 收到前任何以旧 `Prior₀` 发起的共享 `Cut` 均被 `FENCE` 拒绝。 |

**关键验证：** 在上述四条规则下，任何时刻都不会出现「栈内旧帧配新态」「`UseDecl` 被就地篡改」或「旧版本代理在未知分裂的情况下与新版本代理协同落刀」。

---

## 四、`M4 (契/责)` 自身的可修正性与可争议性：不破 `独 ⊭`、不陷元回归的动力学设计

**原问：** 依 [`AGENTS.md`](../../../AGENTS.md)（「倘若这次调节也错了，后来者凭什么发现，又怎样改得动？」）与 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)，`M4` 中的规范、权限与阈值自身如何在系统内部被质疑、日落与修订，同时既不违反 `独 ⊭`（[`Boundaries.ParamIndep`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L148-L182)），也不引发「谁监管监管者」的无限元回归？

### 4.1 教训锚点：`BrakeReview.lean` 暴露的「死锁/空真」规范陷阱 `[已证]`

[`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L421-L480) 与 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L35-L241) 用零公理机器证明了一个极为深刻的规范工程漏洞（`DE-06`）：
1. **死掉的撤销门（[`noQuorumAfterInvocation`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L64-L73)）：** `constitutionalBrakeProcess` 声明了 `.quorumRevoke` 动作，但 `.invokeBrake` 把 `quorumVotes` 归零，且整个四动作状态机中**没有任何一条转移能增加 `quorumVotes`**。于是在任何 `0 < quorumThreshold` 下，受影响方表决撤销永远 `¬ Enabled`；
2. **只存在恢复路径 ≠ 必然恢复（[`possibleVersusInevitable`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L209-L216)）：** 即使存在 `.tick` 日落到期恢复路径（`OpenFuture`），同一状态上依然容许一条无限重复 `.invokeBrake` 的合法运行 `repeated`，令刹车**永久锁死**。

把这面镜子照向 v2 的 `M4`：如果 `M4` 里的 `Authorized(i, a, h)`、`CanRevoke(i, c, h)` 与 `愿` 阈值只是静态外部谓词，系统就会重演同样两类错误——**要么写了一条看似可撤回却在动力学上永不可达的条款，要么允许既得权限者无限续期而无人能撼动**。

### 4.2 后来者凭什么发现 `M4` 本身错了？（不越 `独 ⊭` 的三条可观测判据）

依 [`Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L174-L182) 与 [`physicalCompatOrthogonalToNormative`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) `[已证]`，事实/动力学推不出「应当追求哪个终极价值」。但这**绝不**意味着系统对 `M4` 的失误是盲的——后来者可从 `M1–M3` 的**内部一致性与实测后果**发现三类无需新价值公理即可证成的 `M4` 故障：

1. **「保底承诺 vs 实测违约」反驳（针对 `愿` 阈值）：** 任何 `愿` 阈值 $\tau$（如容差 $\le 10$ 或 `sunsetMax`）在登记时都附带一个**工具性安全声明**（即 `UseDecl` 中的 `ThresholdSafe(τ) → Guard`）。一旦外部回执（`M3`）或 [`StorageEscape`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean#L63-L92) 证实在未越过 $\tau$ 时仍发生了不可接受崩溃，`M1/M3` 即可证 $\neg (\text{ThresholdOK}(\tau) \to \text{Guard})$——**客观证明旧调节错了（无需由系统选出新目标 $\tau'$，只需宣布当前 $\tau$ 失去安全保底）**。
2. **「控制可达性死锁 / 无限续期漏洞」静态审计（针对 `M4` 状态机，继承 `BrakeReview` 方法）：** 对每一条宣称可撤销/有期限的 `M4` 规范，在 `M1/M2` 中自动检验两条结构条件：
   - *非空撤销可达性：* `∃ trace, Reach(Active, Revoked)` 且其中存在 `Enabled · ContestVote` 增票路径（直接拦截 `DE-06` 空动作）；
   - *无无限自续期（Bounded Re-invocation）：* 不存在允许原触发者单方面无限重置 `ticksRemaining` 的 `Run`（直接拦截 `BrakeReview.repeated`）。
3. **「权责失配」追踪（`Affected \ CanRevoke` 缺口）：** 迟到 `Post-Cut Impact Notice` 在追溯世系后输出实际受损者集合 `Affected(j, a, h)`。若发现存在 `j ∈ Affected` 而当前 `M4` 中既 `¬ Authorized(j)` 又 `¬ CanContest(j)`，系统显式向人类治理界面上报 **`RepresentationGap(j, norm_id)`（标记为 `M4` 合法性待审项 `未`）**。

### 4.3 后来者怎样改得动，且不陷入无限元回归？（`NormRecord` + 双锚终止结构 `[构造/规范]`）

**第一步：把 `M4` 规则动态化为有限生命周期 `NormRecord(NormId)`**  
每条权限 `Authorized`、阈值 `愿`、或紧急制动规则均作为只增纪年里的一个 `NormRecord` 实例，遵循受控有限状态机 `NormProcess`：
```text
Proposed(author) ──[人/法定人数签发]──► Active(valid_until, reinvoke_budget, contest_votes, quorum)
                                           │
         ┌─────────────────────────────────┼─────────────────────────────────┐
         │ (① valid_until 到期 且            │ (② 受影响者/监督者执行真实增票      │ (③ 依附的 UseDecl/安全声明
         │  reinvoke_budget == 0 或未获      │  ContestVote, 达到 quorum)       │  被 Receipt 驳斥为 悖)
         │  独立第三方法定人数重批)            ▼                                 ▼
         ▼                             Contested / Revoked ◄─────────────────┘
   Expired_Sunset                      (立即冻结关联 Cut 发射，转入 OpenLocus)
```
与旧 [`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L421-L480) 的三处决定性区别：
- **真增票路径：** `ContestVote(j)` 对任何登记的 `j ∈ Affected ∪ Oversight` 是真实 `Enabled` 动作且严格递增 `contest_votes`（解决 `noQuorumAfterInvocation`）。
- **严格消耗的重触发预算（`reinvoke_budget`）：** 每次 `invoke` / `renew` 强制使 `reinvoke_budget` 减 1；只有**写闭包之外的独立法定人数**（满足 [`AirGapCut`](../../../formal/Dao/Core/Kernel/Observation.lean#L18) 隔离）才能在冷却期后重新批准新周期（彻底封死 `BrakeReview.repeated` 无限循环）。
- **不违背 `独 ⊭` 的默认态转化：** 无论是 `Expired_Sunset`、`Contested/Revoked` 还是关联回执 `Refuted`，**机器的唯一自主权限是「撤销当前正动作权限、退回悬置安全态（Fail-Closed for AI `Cut` / Sunset-Release for AI-blocking `Brake`）」，绝不越权自动编造新的 `愿` 数值**。新阈值 $\tau'$ 或新授权 `Authorized'` 必须由后来者/外部人类主体通过提交新 `NormRecord(NormId')`（`supersedes: NormId`）完成。

**第二步：为什么不会陷入「谁修改修改规则的元规则」的无限回归？**  
因为系统只设**两层**，在底层的终止锚不是一条「更高级的元规范」，而是**两项不依赖规范推理的物理/操作边界**：
1. **底层锚 A · 写闭包隔离（`AirGapCut`，[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L18) & [`CoAlignment.lean#L604`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L604)）：** 执行 `NormRecord` 日落倒计时、统计 `contest_votes`、以及卡住 `Cut` 原子 `FENCE` 的 `S1` 账本引擎，其代码与密钥签名锚位于 AI 及当前当权主体（`Authorized` 持有者）的写闭包之外（`¬ WriteClosure G actorWrite keyAnchor`）。当权者改不动计票器和日落钟。
2. **底层锚 B · 不对称安全归宿（Asymmetric Constitutional Floor）：**
   - 当**机器对外落刀的授权 `NormRecord`** 过期、起争议或元争议僵持时，系统默认退回 **`Fail-Closed`（禁 `Cut` / 报 `OpenLocus`）**；
   - 当**阻断人类介入的紧急限制 `Brake`** 到期或耗尽 `reinvoke_budget` 时，系统默认退回 **`Sunset-Release`（释放至外部人类主权 `humanAgencyPreserved`）**。

修改这两条底层物理/宪法约束本身，不属于系统内部自动转移（正如改写 [`AGENTS.md`](../../../AGENTS.md) 或硬件密钥只能是系统外人类明确授权的仓库治理行为），从而使元回归**严格在深度 1 终止**。

---

## 五、全系统闭环检查（`M1 ↔ Φ ↔ M2/M3 ↔ M4 ↔ World ↔ Evolution`）

### 5.1 对 `16` 原图的六项结构缺陷诊断 `[实证/读码]`

对照 [`16 §2.4`](16-unified-picture-and-blueprint-v2.zh.md#L78-L102) 与 [`12 §8.1`](12-complete-topo-dynamics.zh.md#L215-L241) 的闭环图，逐边审查出 **6 处断边、错位与死循环隐患**：

1. **架构错位：`World → Φ → M1` 掩盖了 `M1` 与 `World` 的隔离。** `16` L80–91 把 `Φ` 画在 `World` 与 `(M1, M2/M3)` 之间，使图形看似 `World` 直接喂给 `M1`。实际上 **`Φ` 是 `M1 (理)` 与 `M2/M3 (事/验)` 之间的桥梁**；唯有 `M2/M3` 直接与 `World` 发生 `Receipt`（入）与 `Cut`（出）交互。
2. **孤立节点：`M4 (契/责)` 缺 3 条输出边与 1 条输入边。** `16` L101 把 `M4` 孤零零写在底栏，漏画了：
   - `M4 (愿 阈值与口径) → M3 (ReceiptLedger)`（决定实测值落入 `Valid / Straddles / Refuted`）；
   - `M4 (NormRecord.Authorized) → M2 (Cut FENCE)`（授权才可发刀）；
   - `M4 (人/法定人数裁决) → Evolution`（裁决走 `退` 还是进 `开维`、确认 `凝结` 独立性）；
   - `(M3 ImpactNotice + M1/M2 死锁/capture 审计) → M4`（反馈给 `M4` 触发争辩与日落修正——即第四节）。
3. **死胡同节点：`⑦ 演化` 在 `16` 中只进不出。** `16` L98–100 画了 `(M1, M2/M3) → ⑦ 演化`，却**没有画回流边**，必须显式拆为四条分流：
   - `解字 → M3`（恢复 $\tau_\pi$ 细切片）；
   - `开维 → M3 (τ_O₂, CoverStageExpansion) + Φ (UseState 重开) [+ M1 备选新定义]`；
   - `凝结 → M1 (CompressionPoint Def) + M3 (因果商)`；
   - `退 → M3/M2 (UseState 退场 + WorldLineage 污名) + M4 (吊销/警示)`。
4. **隐藏死循环 A（`ScopedCharts` 免费空转）：** 若缺少 **`M2 (ScopedCharts) → TimeEnvelope (clock, agency)`** 的单调计费边，系统可在接近 `t_dead` 时在认识栈内无限试探直至错过干预期限而不自知。
5. **隐藏死循环 B（`Indeterminate` 无出口）：** `16` 的 `Cut` 状态机止于 `Confirmed | Failed | Indeterminate`；若无 **`Indeterminate → ReconciliationProbe (World → M3) → Confirmed | Failed`** 回路，单个超时 `Cut` 将永久锁死后续 `WorldToken`。
6. **自举伪闭环风险（`M3 ↔ Φ ↔ M4` 事后调门槛）：** 若 `Evolution` 撞墙后允许回过头来直接修改 `M4` 阈值或缩小 `Φ` 的 `world_target` 来让旧回执重新变绿，就会重演 `DE-14` / `DE-24` 自证过家家。必须加**时序锁**：`epoch(PreReg(UseDecl, M4_threshold)) < epoch(Receipt)`，且 `开维` 的新 `probe` 只能从 **`World → M3` 碰撞**或 **`M4 (闻)` 外部人工提出**并过未见留出检验进入。

### 5.2 补全后的全系统闭环拓扑图 `[构造/规范]`

```text
                      ┌───────────────────────────────────────────────────────────┐
                      │         外部世界 World (P_world, Reach, 物理与随机响应)       │
                      └──────┬─────────────────────────────────────────────▲──────┘
                             │ ① Receipt / 物理碰撞 / 新探针观测            │ ⑤ 原子 Cut (FENCE校验:
                             │   (P0-4强校验 + 探针扰动记账)                │    WorldToken Clean +
                             ▼                                             │    UseState Valid + M4有效)
  ┌──────────────────────────┴───────────────────┐                         │
  │      M3 · 验 (Observation & Receipt)          │◄──[Indeterminate 对账]──┤
  │  · τ_π, CoverSite, Continuation.SameRel       │                         │
  │  · 跨主体 PriorSnapshot 握手 & 1D Sync         │         ┌───────────────┴──────────────┐
  │  · 非二值 ReceiptLedger & 世系污名传播         │◄───────►│    M2 · 事/流 (Process)      │
  └──────▲─────────────────────────────┬─────────┘ 认知/运行 │ · ScopedCharts(扣clock/agency)│
         │                             │           双层耦合   │ · Cut 4态 + WorldLineage污名  │
         │      ┌───────────────┐      │                     └───────▲──────────────┬───────┘
         └─────►│ Φ · 解释桥梁   │◄─────┼─────────────────────────────┘              │
                │ · 展开Δ_formal │      │                                            │
                │ · 5项保持(Timed│      │ (② 不可变 UseDecl                          │ (M2 消耗
                │   Bidirectional│      │  + 实时重算 UseState)                       │  clock/budget)
                │   Sim + 包络)  │      │                                            ▼
                └───────▲───────┘      │                                  [TimeEnvelope / 期限]
                        │              │                                            │
                        ▼              │ (⑤' 撞墙/分裂/逾期触发演化；                   │
          ┌─────────────┴───────┐      │  预注册锁: PreReg < Receipt)               │
          │    M1 · 理 (Form)    │      ▼                                            │
          │ · KERNEL-0⁻ (2条目)  │   ┌─────────────────────────────────────┐        │
          │ · 纯推演 (验 ⊭)      │   │  ⑦ 演化 (Evolution)                 │        │
          │ · ControlReach 审计  │   │  · 解字 ──► M3 (恢复旧细切片)       │        │
          └─────────────▲───────┘   │  · 开维(外生probe) ──► M3+Φ(+M1)    │        │
                        │           │  · 凝结(+c_drift) ──► M1+M3         │        │
                        └───────────┤  · 退(只增纪年) ──► M3/M2+M4        │        │
                                    └──────────────▲──────────────┬───────┘        │
                                                   │ (M4 裁决     │ (ImpactNotice / │
                                                   │  退 vs 开维) │  死锁/违约告警)  │
                                                   │              ▼                │
          ┌────────────────────────────────────────┴───────────────────────────────┴──┐
          │         M4 · 契/责 (NormRecord: 愿阈值, 闻署名, 授权/受累/可撤回)             │
          │  · 有限日落 valid_until + 递减 reinvoke_budget + 真 enabled ContestVote   │
          │  · 锚定于底层 AirGapCut + (Fail-Closed / Sunset-Release) 宪法双底          │
          └───────────────────────────────────────────────────────────────────────────┘
```

---

## 六、可落地的最小补丁清单（供 v3 / 工程基线吸收）

1. **`16 §2.4 / §3.1`（动力学数学底座升级）：** 把 `Synced ↔ ResetsOn`、`Continuation.Same`、`ScopedCharts` 与 `Φ ② 步进模拟` 从确定性 `foldl` 正式替换为本文 §1.1–§1.4 给出的 `NonVacResetsOn / RelSynced`、`SameRel (Gfp BisimOp)`、时钟–预算耦合计费 `ScopedCharts` 与按主张极性分向的 `TimedSim`。
2. **`16 §3.1`（并发与世系污名规则）：** 在 `Cut` 规范中加入 `Authorized → Submitted` 单序列原子 `FENCE`、`WorldNode.inherited_uses / taint` 世系传染、`Indeterminate → ReconciliationProbe` 出口与 `ReconciliationCut` 解污流程（§2.2–§2.3）。
3. **`16 §2.4 ⑦`（演化期在飞迁移协议）：** 明确 `StageEpoch` 快照隔离与三类对象迁移矩阵（§3.2），强制要求 `开维` 后重跑 `CoverStageExpansion` 与 `Continuation.extensionIff`，并把 `PriorSnapshot` 升级为含 `stage_epoch` 的防混代握手。
4. **`16 §3.1 M4`（可修正规范机）：** 将 `M4` 从静态谓词列表升级为带 `valid_until`、递减 `reinvoke_budget`、`Enabled` 真实 `ContestVote` 及 `AirGapCut` 双底锚定的 `NormRecord`（§4.3），消除 [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) 揭示的死表决与无限续期漏洞。
5. **`16 §2.4`（系统闭环图替换）：** 采用 §5.2 修正后的闭环图，补齐 `M4` 与 `演化` 的双向反馈箭头及预注册时序锁。
