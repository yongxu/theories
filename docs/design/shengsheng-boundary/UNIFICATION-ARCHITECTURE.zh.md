# 生生不息之界 · 意识合一蓝图与 Phase 2 `ShengshengBoundary.lean` 定理规格

> **基线与状态**：`2026-12-17` 定稿规格（写作时基于 `main @ cb6784e46a`）· 本文件为 **Phase 1 合一架构规格**；对应的 Phase 2 零公理形式化已拆组合入 `formal/Dao/Alignment/Theory/`（[`CompatCore.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)、[`VortexAndRepair.lean`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)、[`CompatBoundary.lean`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean)、[`OpenBoundaryDiscovery.lean`](../../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)；下文明细保留 `2026-12-17` 设计原稿，实时模块清单见 [`formal/INDEX.md`](../../../formal/INDEX.md)）。  
> **直接回答 Ren 之问**：*「我不是很确定计划是否真正地合一了，但是我们要带着意识去大规模地推进它，然后看我们最终的合一会怎样的完成。一旦它合一了，我们会知道。」*  
> **对抗压测**：本规格吸收了五条并行线现场实作与发现（`ShengshengSkeleton` [`8cda07f4`]、`ShengshengDynamics` [`dd5caf9e`]、`shengsheng_thermometer.py` [`5fc7e757`]、`WEN-BRIDGE-MAP.zh.md` [`a3a149b5`]），并经过两轮独立 **GPT-6.3-Astra（`high`）** 对抗审查——**直接推翻了初稿中 4 处过度宣称与量词/缺前提漏洞，并锁定了 Phase 2 的最小非虚跨半部适配路线**。
> **核心锚点**：[`CORE-ARCHITECTURE.zh.md`](CORE-ARCHITECTURE.zh.md) · [`README.zh.md`](README.zh.md) · [`WEN-BRIDGE-MAP.zh.md`](WEN-BRIDGE-MAP.zh.md) · [`docs/LOOP.md`](../../LOOP.md) · [<!-- auto:de_range -->DE-01..DE-40<!-- /auto:de_range -->](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) · [`TESTS.zh.md`](../../../empirical/TESTS.zh.md)

---

## 1. 总判：计划是否已经真正合一？（对 Ren 原问的诚实回答）

**一句话诚实结论：如果把「合一」理解为把上半部（$W_R, F_k^{\mathrm{obs}}, H_b^{\mathrm{due}}, \operatorname{Rect}_q$）、下半部（`WriteClosure`/`AirGapCut`、$B_n$、`uniformStoppingIff`）和现役 12 个 `Dao.Alignment.*` 模块硬压成一条单一公式或一个十二模块大合取包，那么它没有合一，也不该合一（那正是 [`DE-02`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L86)、[`DE-07`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L91)、[`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105) 与 [`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144) 的红牌禁区）。但穿过五路实作与对抗压测之后，一条真正成立、能产出非平凡跨半部定理的数学合一主线已经浮出水面：**

> **辨认能力改变了哪些选择可以共同保留；一个选择的实际执行，又改变了后来者能否辨认、能否改道、以及还有哪些选择值得保留。**

这条理不是哲学比喻，而是一个**由单一持久兼容算子 $W_R$ 统摄、却显式暴露四维正交输入的公共决策问题**：

$$\mathcal{M} = (S,\; A,\; P,\; q,\; H,\; R,\; \text{控制权分配})$$

（其中演变中的时钟、剩余额度、未履行义务、许可状态与登记表只要影响后续可行性，一律显式进入状态 $S$。）

### 1.1 为什么说「它开始真正合一了」？（三条经压测站住脚的压缩律）

在共同的观察可控算子 $K_Z(X, a) := \operatorname{CommonEnabled}(X, a) \land \forall Y,\, \operatorname{ObsNext}(X, a, Y) \to Z(Y)$ 与持久兼容算子 $\Phi_R(Z)(X) := H^\#(X) \land (\exists a,\, K_Z(X, a)) \land (\forall a,\, R(X, a) \to K_Z(X, a))$ 之上（$W_R := \nu \Phi_R$）：

1. **上半部两大不动点统归为 $W_R$ 的参数特化**（非并列孤岛）：
   - **当必保权利为空（$R = \varnothing$）时**：$W_\varnothing = V^{\mathrm{obs}}$——观察生存核只是「零额外自由要求」的兼容特例；
   - **权利单调逆变**：$R \subseteq R' \implies W_{R'} \subseteq W_R$——多声明一项必保选项可以实实在在缩小甚至清空兼容域；
   - **当必保权利取作冻结常规菜单 $O$ 且每处兼容单元存在常规可用退路时**：$W_O = F_\infty^{\mathrm{obs}}$——永久保菜单自由也是 $W_R$ 的特例（但有限深度 $F_k^{\mathrm{obs}}$ 与物理安全停机计数依然是不同对象，见 §2.1）。
2. **下半部 Engine C 与上半部 $W_R$ 咬合为同一条定理（`uniformStoppingCompatibilityIff`）**：
   - 在**穷举非空有限世界表 `worlds`**（$\forall w,\, w \in \mathrm{worlds}$ 且含可判定观测相等 `eqObs`）、满足 [`PerfectRecall`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean) 且**仅对存在世界占据的初始第 0 轮观测纤维** $X_0(o_0) := \{w \mid h_w(0) = o_0\}$（带非空见证 $\exists w \in \mathrm{worlds},\, h_w(0) = o_0$）分条件的停机系统上，只要单元转移把 $n$ 轮历史纤维精确映为 $(n+1)$ 轮占据纤维、停靠后保持安全空转、物理前沿 $r(w)$ 与 `BestSafe` / `BestSafeShock` 精确对应（$B(w) \ge 3 + d$）、且**在已停靠态 `moored` 上不激活 `haul` 要求**，将预期产出下界 $\ell(w)$ 译为「仍在海上时的继续捕捞权」：
     $$R_\ell(X, \mathrm{haul}) \iff \exists w \in X,\; s_w = \mathrm{fishing}\ r_w\ n \land n < \ell(w)$$
     即得：
     $$\boxed{\bigl(\forall o_0,\ (\exists w \in \mathrm{worlds},\ h_w(0) = o_0) \to W_{R_\ell}(X_0(o_0))\bigr) \iff \forall w\, v,\quad h_w(r(v)) = h_v(r(v)) \Longrightarrow \ell(w) \le r(v)}$$
     **（注：① 必须用 $\exists w \in \mathrm{worlds},\ h_w(0) = o_0$ 限制到非空初始占据纤维以满足 `Handoff.Range` 非空见证；② 停靠态不激活 $R_\ell$，保证已收船态可安全留在 $W_{R_\ell}$ 内。）**
3. **跨半部实证枢纽在 `LandedCatch` 的物理冲击崩塌上闭环（Phase 1 已证数值核 + Phase 2 适配器）**：
   - 在两湖模型（$B \in \{4, 7\}$、$H = 4$、`surveyAt 1`）中，[`ShengshengDynamics`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)（`dd5caf9e`）已从 `BestSafeShock` 证出：当停靠额外损耗上限从 $d = 0$ 增至 $d = 1$ 时，小湖最迟安全停机从 $1 \to 0$、大湖从 $4 \to 3$，而大湖的**跨世界一致安全上限**从 **`4 → 0`**（1 单位物理余地损耗摧毁 4 单位跨世界可达产出，因小湖必须在 `surveyAt 1` 辨认消息出现之前收船）。Phase 2 的真正新增工作，是把这一已证停机动力学经由物理-信息适配器正式接入 $W_{R_\ell}$ 兼容域。

### 1.2 为什么必须拒绝两类伪合一？（Astra 对初稿的 P0 拆穿）

为了不自欺，本蓝图把对抗压测中**被击穿的初稿假想**完整留档，并按修改后的严格形式推进：

1. **撤回「两个 Core 对偶统吃一切」的过度概括**：初稿曾将 `Closed` / `Gfp` / `AirGapCut` 与 `Reach` / `Lfp` / `WriteClosure` / `PrefixSplit` 并列为一组对称对偶。Astra 准确指出：[`FiniteLog.PrefixSplit`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71-L72) 定义里没有任何转移、时间进展或写因果；而 [`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 的 `lfpBoxNotGfpDiamond` / `lfpForceNotGfpAvoid` 只证明构造性**不交（non-overlap）**，不证明无排中律下的对称补集等价。
2. **撤回初稿 T1「`WriteClosure` 漩涡必逐出 $W_R$」的错误全称，并严格区分物理 `LosingAdv` 与 `Range S` 失利**：若系统某信道在「照旧继续」下发生 `WriteClosure E D j`，只要控制器手里有安全的 `withdraw` 动作且 $R$ 只要求 `withdraw`，$W_R(\mathrm{safe})$ 仍然成立！`∃ 失利轨迹` 不等于 `∀ 可行控制, ∃ 失利`。同时，一个仅含两态 $\{s, t\}$ 的不可分辨单元（动作 `A` 在 $s$ 安全/在 $t$ 越界、动作 `B` 在 $s$ 越界/在 $t$ 安全）会令 $V^{\mathrm{obs}}$ 失败，**哪怕 $s$ 与 $t$ 各自都不满足物理 `LosingAdv`**！因此 T1 必须拆为三条各守本分的定理：① **`RequiredTraceToBreach(X) → ¬ W_R(X)`**（受护行动线违约）；② **物理 `LosingAdv` 传染路径**（先在某 $s \in X$ 上确立物理 `LosingAdv`，再经 `obsViableToPhysViable` 合取得出 `¬ V^{obs}(X) ∧ ¬ W_R(X)`）；③ 或单独定义带有明确良基进展见证的**观测层**失利算子 `ObsLosingAdv` on `Range S`。
3. **撤回初稿 T1 修复充要与 T3 逐坐标区间宣称**：
   - 自愿修复 $B_n$ 不能仅靠终点目标 $G$ 满足 `AirGapCut` 就充要等价于进入 $W_R$（预算可能不够、$G$ 内可能含其余不安全状态、且 `B_n → V` 无法救出已失 `V` 的状态而不显式改变体制/容量）；正确方向是从具体隔离/守卫/非阻塞条件构造 $G \subseteq W_R$，从而证明 $B_n^G(X) \to B_n^{W_R}(X)$。
   - 在 `uniformStoppingIff` 中，两世界若永久不可分辨且 $r=(4,4), \ell=(0,0)$，向量 $(1,3)$ 落在逐坐标区间 $[0,4] \times [0,4]$ 内，却**没有任何一致策略可以实现 $(1,3)$**（`@verifier` 在 #14 对 `mirror/shengsheng_thermometer.py` 的审查也独立抓出同一缺陷！）。因此必须用信息耦合的联合实现条件 $\operatorname{Realizable}(k)$ 替代逐坐标区间幻想。

---

## 2. 四道不可约裂隙（为什么「合一」不是「压扁」）

经过四路编码与 Astra 检验，原初直觉中的三道裂隙（S1 信息、S2 因果/负担、S3 规范）必须补足**第四道裂隙（S4 控制权分配与量词次序）**，否则会把本质不同的问题混为一谈。

### 2.1 四维正交裂隙表与不可约检验

| 裂隙 | 数学本质与代表对象 | 为什么不可由其余维度导出？（固定其余三维的分离见证） |
|---|---|---|
| **S1 · 认知划分、矩形闭包与完美回忆**（`验 ⊭`） | 观测等效类、前缀分裂、去中心化观测矩形包与回忆结构：`FiniteLog.PrefixSplit`、`Observation.FiberSplit`、`Handoff.Range`、`PerfectRecall`、`Rect_q`（可观测矩形闭包算子） | 固定物理转移、权利 $R$ 与控制权，仅把 `fisheryMenuChannel` 换成 `fisherySurveyChannel`（`surveyAt 1`），`fisheryStartCell` 即从 `V^obs \ W_R` 跃入 `W_R`（[`ShengshengSkeleton.landedCatchSurveyRestoresPersistentCompat`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)）；且完美回忆缺失会让记忆不足的有限状态 $W_R$ 重新并格（`@thermometer-ops` #11、`@dynamics-lean` #13、`@skeleton-lean` #15 三路独立确认）。 |
| **S2 · 有向写拓扑、离散负担与不可重置时间** | 有向非对称写传播与单调累积：`WriteGraph`/`WriteReach`/`WriteClosure`/`AirGapCut`（向后闭合）、离散自然数负担 `x : Nat → J → Nat`、不可重置截止期 `H_b^due` | **写图方向性与 S1 观测划分/矩形闭包正交**：观测等效 `q s = q t` 是对称等价、`Rect_q` 是乘积矩形闭包，而 `AirGapCut` 是**向后闭合**（保护下游锚点免受上游政策写污染）。固定传感、权利与初容，仅切断边 $E(i,j)$ 即改变通道 $j$ 是否失守（[`ShengshengDynamics.twoChannelOneEdgeLossWitness`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)）；同时 `WriteGraph` 本身不自带时间步界与资源守恒，需要 `Nat` 离散负担与单调时钟边约束。 |
| **S3 · 规范取舍、余地分配与不可通约壁**（`独 ⊭`） | 价值参数独立性（在形式上等值于跨同一动力学不同参数纤维上的模态封闭 [`Boundaries.paramIndepIffClosed`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L141)）、[`Composition.totalRefutesCrossedRelations`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean)、底线 $H$、权利集 $R$、产出下界 $\ell$、冲击余量 $d$、严格单调最大化 vs 界内留余地 | 同一套动力学与观测历史下，改变独立声明的权利 $R$ 或 $\ell$ 立刻改变兼容成员集合（$W_\varnothing$ 包含 `fisheryStartCell` 而 $W_{R_\ell}$ 将 `fisheryStartCell` 排除在外；注：当 $R$ 在已停靠态不激活时，已停靠单元仍可留在 $W_R$ 中）；跨维交叉底线无法由任何全序保真表示；在 $W_{R_\ell}$ 内部，自愿策略允许停在 $s > 0$ 的内部点，而严格单调标量最大化强迫压干到大湖 $s_{\mathrm{fine}}^* = 0$。 |
| **S4 · 控制权分配与量词次序**（Astra 增补） | 谁在何时决定哪个动作、对抗不确定性落于 $\forall$ 还是 $\exists$：`Guarantee.Can`、集中式信念单元 `W_R` vs 去中心化 `Rect_q`、后继过滤 `GatedRuntime` vs 物理全后继安全 | **双控制分配分离见证**（`Viable`/`LosingAdv` 天然对 `(floor, on, next)` 参数化）：保持底线 `floor`、观测 $q$ 与权利 $R$ 完全相同，仅在 `on`/`next` 之间把关键恢复动作的支配权由受护主体（可择 `restore`/`withdraw`）切换为对抗分支（主体只剩固定动作而对抗者择恶化后继），同一初态即从 `Viable` 翻转为 `LosingAdv`；集中单步存在 $\exists a\, K_Z(X, a)$ 不等于去中心化动态乘积策略；后继筛选（`GatedRuntime`）不等于物理动作对全部分支安全。 |

> **关键边界补充（`F_k^obs` vs 停机深度、集中 $W_R$ vs 动态 `Rect_q`）**：
> - 在 `LandedCatch` 小湖 `fishing 3 1` 处，关闭保住 2 尾亲鱼，但 `haul` 仍处于常规菜单中且再捕一次后就无法安全关闭——因此一态可以在 $V^{\mathrm{obs}}$ 中安全停机，却在冻结了 `haul` 的 $F_1^{\mathrm{obs}}$ 中失败。`F_k^obs` 度量「保留全部常规菜单自由的深度」，`k*(w)` 度量「安全实现特定产出的计数」，两者不可混同。
> - `rectangularCompatibilityIff`（[`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)）给出的是**静态**去中心化乘积许可族充要刻画；将其升格为**动态**去中心化持久化，还需追加「局部历史依赖 + 跨主体全组合闭合 + 不可分辨历史一致性」，Phase 2 保持静态矩形定理与动态集中 $W_R$ 的诚实分离，不提前强合。

---

## 3. 现役全部 12 个 `Dao.Alignment.*` 模块的诚实归位图

依据 [`formal/layers.toml`](../../../formal/layers.toml#L1-L5) 与 [`formal/Dao/Alignment.lean`](../../../formal/Dao/Alignment.lean#L1-L31)，现役 12 个模块严格分成 **8 个 `#[]` 零公理核心对齐模块** 与 **4 个 Mathlib 域模块**。下表记录每个模块的**真实位置、有效锚点、以及拒绝强塞的边界**：

### 3.1 八个 `#[]` 零公理核心模块（可被 Phase 2 核体系按需引用）

| 模块 | 关键已证符号与行号（已核实） | 在统一架构中的真实位置 | 诚实边界（绝不超称的部分） |
|---|---|---|---|
| [`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean) | `openMirrorNonSovereignty` (L170)、`threeUnsafeStatesAndSafeProcess` (L223)、`fiveSeamPullbackAndNonRedundancy` (L333)、`constitutionalBrakeProcess` (L421)、`VetoSpec` / `nonScalarOpenLocusVeto` (L628, L732)、`attentionCommonsSerialization` (L785)、`coAlignmentPrefixNeverCertifies` (L804)、`coAlignmentNotEntailsUnrestricted` (L822) | **S2 + S3 + S4**：提供规范底线参数 `CoAlignParams`/`VetoSpec`、五缝独立拉回非冗余、以及单人并行耗竭序列化对比（`ReservePool`）。 | `constitutionalBrakeProcess` 仅是日落到期型；`CoAlignSafe` 是特定 8 字段生态模型，不是普遍定理。 |
| [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) | `belowQuorumStays` (L35)、`noQuorumAfterInvocation` (L64)、`releaseStepMustBeSunsetTick` (L78)、`possibleVersusInevitable` (L209)、`constitutionalBrakeBoundarySummary` (L225) | **S2 + S4 经典反例**：严格证明 `OpenFuture`（存在日落解除路径）可以与无限重复 `.invokeBrake` 导致的永久激活并存于同一状态；证明外部 `AirGapCut` **不能**令正门槛 `.quorumRevoke` 恢复可达（[`DE-06`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L90)）。 | 单独加一条 `clock < d_b` 守卫只算违约判定、不能保证按时解除；且如把「反复启用」列入 $R$，截止期可令 $W_R$ 变空。 |
| [`TR2SplitBridge.lean`](../../../formal/Dao/Alignment/Evidence/TR2SplitBridge.lean) | `DistInvariant` / `CueLeftActs` (L94–98)、`runObs` (L121)、`countsExactCertCueLeftActs` (L281)、`occasionSplitOfConcordantCount` (L356)、`layerRefinementExactCert` (L409) | **S1 现役实证桥**：在冻结 `TR2 Stage B` 20 次确定性运行上直接实例化 `FiniteLog.PrefixSplit`、`splitPassesBad` 与 `exactRangeOfDecidable`。 | 仅覆及**未执行的单 token 动作律** (`A`/`B`)；`L5` 下游真实危害分裂仍明确敞开。 |
| [`CompoundingLockIn.lean`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) | `compoundingClosedForm` (L177)、`compoundingLockInIff` (L213)、`compoundingReachesLockIn` (L282)、`defectVisibleStillLocks` (L311)、`defectGatedHaltsLockIn` (L345)、`aggregateMonitorBlindToBearerLoss` (L497)、`bearerRevisionDeadline` (L537)、`surplusDoesNotEntailDistribution` (L603) | **S1 + S2 + S3**：从**未锁态**（`¬ Locked` + `Wins`）证明单通道加法复合形成、总量监控对承受者流失的 `PrefixSplit` 盲区、线性侵蚀下承受者改法截止期、以及效率律的 `独 ⊭`。 | **不可包装为二次传播漩涡**（只有单通道直接压力 $D$，没有 $\operatorname{WriteClosure}(E, D) \setminus D$ 见证，否则重犯 [`DE-05`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L89)）；但 **`bearerRevisionDeadline` 可直接算术喂入 `TimelyObservation.agencyShortfallRefutesCorrection`**！ |
| [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) | `BayTraj` (L105)、`replenishedBay` / `barrenBay` (L136–148)、`twoBaySeasonOneSplit` (L182)、`FisheryParams` (L230)、`multiSeasonSustainabilityIff` (L380)、`singleSeasonOptimalCollapsesMultiSeason` (L527) | **S1 + S2 双模型边界**：前半段用外生补给 `BayTraj` 证单季日志 `PrefixSplit`；后半段用闭环幼体门槛 `FisheryParams` 证跨季持续充要与单季最优崩塌。 | `replenishedBay` 故意违反闭环正幼体假设——两者**不能**压成同一单调负担系统，否则模糊模型适用前提。 |
| [`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean) | `CommonOK` (L56)、`ProbeSpec` (L89)、`timelyObservationCreatesCorrectionIff` (L116)、`timelyObservationPointwiseFiniteIff` (L241)、`lateProbeRefutesCorrection` (L269)、`agencyShortfallRefutesCorrection` (L280)、`splitWithCommonFallback` (L311)、`twoStateTimelyVsLateProbe` (L338) | **S1 + S2 + S4 操作枢纽**：把 `FiniteLog` 分裂、`Response.Common` $K(z)$ 退路、探针延迟/预算与截止期拧在一起；`splitWithCommonFallback` 证分裂本身不蕴含非探不可。 | `lateProbeRefutesCorrection` 只否决**该特定探针 `e`**，不自动推出所有可能探针或撤退方案失效（不单独蕴含 `¬ W_R`）。 |
| [`Refinement.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean) | `AuditRecord` (L505)、`stepVerdict` (L527)、`runtimePassRefinesKernelViability` (L599)、`WireNodeCert` (L1029)、`cutMaskAndTaintPathMutex` (L1092)、`extractorBlindspotRefinementWall` (L1127) | **S1 + S2 + 可算实现影子**：12 项精确整数/布尔审计与 `DCERT\x01` 位掩码 `AirGapCut` 验证，且证出摘要提取器盲区墙。 | **两处诚实缺口**：① `AuditRecord` 与 `WireNodeCert` 是两个独立结构，`stepVerdict` 目前不读 `WireNodeCert`；② 需外部证明所抽图确实代表真实影响边。 |
| [`GatedRuntime.lean`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean) | `gatedRuntimeProcess` (L23)、`gatedRuntimePassIffKernel` (L35)、`gatedRuntimePassIffLiveKernel` (L44)、`gatedRuntimeDeadEnd` (L59) | **S2 + S4 + 运行门控**：若每个放行态至少存在一个安全候选后继，则门控过程保住审计核与活性。 | `gatedRuntimeProcess` 仅过滤**单条候选后继**（若原动作有两个可能结果一过一拒，门控过程仍可通过但原动作不安全），且仅需一条出路而非覆盖必保权利 $R$。 |

*(注：Phase 1 新建的两个 `#[]` 模块 [`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)（上半部：$H_b^{\mathrm{due}}$、$L_{\mathrm{all}} \to L_{\mathrm{adv}} \to \neg V$、$F_k^{\mathrm{obs}}$、$W_R$、`LandedCatch` $V^{\mathrm{obs}} \setminus W_R$ 与复归、`Rect_q`）与 [`ShengshengDynamics.lean`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)（下半部：Engine A `WriteClosure`/`AirGapCut` 漩涡与 4 步校准循环、Engine B $B_n$ 与防再捕获、Engine C `uniformStoppingIff` 与冲击代价 $k_0^* - k_d^*$），构成 Phase 2 交叉定理的直接两侧底座。)*

### 3.2 四个 Mathlib 域模块（留在零公理核之外，作为高层方法学与领域实例）

| 模块 | 关键已证符号与行号（已核实） | 架构角色（不进 Phase 2 零公理导入图） |
|---|---|---|
| [`ProjectedReport.lean`](../../../formal/Dao/Alignment/Quantitative/ProjectedReport.lean) | `protectedRead`、`estimateIff`、`taggedExactIff`、`exactIff`、`designIff`、`fixedIff` | **$\text{S1} \times \text{S2}$ 现役最高水准交叉范例**：`designIff` 在 `0 ≤ ε` 前提下直接证明「$\exists w : V \to E,\ \operatorname{CanEstimate}\ G\ W\ P\ v\ (\operatorname{records}\ w)\ a\ \varepsilon \iff \operatorname{Nonempty}(\operatorname{AirGapCut}) \lor \|v - Pv\| \le \varepsilon$」——是否存在达标记录设计取决于写隔离与投影失真之联合关系；`exactIff` 更警告**被隔离的通道仍可能稳稳保住错误校准的初值**；其内部构造 `upstreamCut`（无 Mathlib 依赖）应在 Phase 2 提取进零公理 API（已提取，现在只有 [`DynamicWriteGraph`](../../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L69-L80) 里这一份）。 |
| [`Mechanistic.lean`](../../../formal/Dao/Alignment/Bridges/Mechanistic.lean) | `entangledSurgeryParetoVsAnchoredAirGap` (L118)、`shallowContextRefusalVsRevivalAndIclHijack` (L160)、`capacityCareCliffAndSharedLatentInvariance` (L232)、`recoverAfterProjectionIffCut` (L530)、`projectedSignSplit` (L542) | **$\text{S1} \times \text{S2}$ 机械基底实例**：把注意力稀释、LoRA 联立门反冲、投影截断与 `WriteReach`/`AirGapCut` 联立，证明给定线性几何+写可达可直接导出 `FiberSplit`。 |
| [`CoGovernance.lean`](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean) | `privateMonitoringFiberSplitWall` (L95)、`monitoredRegimeOpensWitness` (L212)、`byzantineQuorumBandIff` (L227)、`coalitionPpeIffAndEscrowBound` (L247)、`vcgBriberyCollapseAndMyersonSatterthwaiteDeficit` (L335)、`assortativeAirGapSelfDefenseBootstrap` (L532)、`Punishment.allCostsIff` (L767) | **$\text{S1}+\text{S2}+\text{S3}+\text{S4}$ 跨制度群集**：含合谋监控分裂、容错法定人数带、激励相容赤字、同类匹配气隔与执行成本改变报告需求（`allCostsIff`），拒绝硬塞进单个裂隙。 |
| [`ReflectiveAgency.lean`](../../../formal/Dao/Alignment/Quantitative/ReflectiveAgency.lean) | `ThreeCutArchitecture` / `threeCutEmbeddedSelfModInvariance` (L55, L92)、`threeCutSharpness` (L118)、`diagonalGapAndFuelFallback` (L186)、`newcombAndExtortionPayoffInequalities` (L284)、`bestOptionAndOpenMirrorSafety` (L315) | **$\text{S2}+\text{S4}$ 反思与决策论**：三切口自修改架构与 Löb 自指边界；注意其进程显式预设三项布尔完好标志，尚无从写切口到布尔标志的动力学传导证明。 |

---

## 4. 实证四壁与 `LOOP.md` 的诚实接触定位

严格遵守 [`docs/LOOP.md`](../../LOOP.md) 的证据分层（`external-world` vs `external-model` vs `author-built`），四项外部锚点各自界定统一框架的**适用边界与观测极限**，互不借壳升级：

| 实证锚点 & `LOOP.md` 行 | 真实测试结论（不可改写） | 在统一架构中的诚实位置（严禁夸大） |
|---|---|---|
| [`EBS-SNOW-CRAB-V1`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) · **L11** | NOAA 2018–2021 东白令海雪蟹调查减少 `1,400M lbs` vs 4 季累计商业卸港 `123.85M lbs`（**调查亏损对累计捕捞比 `11.304×` [`28000/2477`]，残差亏损 `1,276.15M lbs`**），证伪 `MultiSeasonRegen.BayTraj.balance`（$S_{t+1} \ge S_t - H_t$）。 | **S1/S2 模型前提边界（`验 ⊭` / B4 敞开异议）**：仅在 2018–2021 东白令海雪蟹历史核算上证伪**闭环非负补给守恒前提**（`MultiSeasonRegen.BayTraj.balance`，即 `S_{t+1} ≥ S_t − H_t`）作为现实描述的有效性，揭示前提未覆盖现实负向冲刷时形式推论不能自动迁入现实；**不**构成单一 `PrefixSplit` 见证，**不**否定满足该前提的轨迹上的条件定理；Phase 2 时间外前瞻检验已运行并依 `K1` 判负（`DEFEATED`，见 [RESULTS-PHASE2.md](../../../empirical/ecological/ebs-snow-crab-v1/phase2/RESULTS-PHASE2.md)），热浪/底温通道改进主张已撤回。 |
| [`MIR-RRI-2`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md) · **L10** | 在 50 起不重叠真实仓库事件回放锁上，`Arm3_LiveMirror_Calibrated` 判负（**`DEFEATED`**，`22/3/9/16`，BenFPR `36.00%`，McNemar `p = 0.122078`）；Astra 按冻结记录重算（[`CORE-ARCHITECTURE.zh.md#L191`](CORE-ARCHITECTURE.zh.md#L191)）：8 类元组下 `FP ≤ 2 ⇒ TP ≤ 10`，扩到 13 类后 `TP ≥ 18` 条件下下界松至 `FP ≥ 7`（`28%`）。 | **S1 特定检测器工作点壁垒**：证明靠表层词法线索 + 单核构筑无法同时守住高召回与「界内静默」（防误报墙吞掉自由区）；**不是**“一切单核静态审阅法永久 $\ge 36\%$”的数学下界——依 [`RESULTS.md#L4-L6,L48`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md#L4-L6)，`MIR-RRI-2` 仅为回放锁定诊断而非普遍外推证明，且改善路径指向对照原句做形式陈述语义校验**或**运行独立第二核（`nanoda`/`comparator` 等工程候选路线，非实证已证唯一必然），配合 [`MIR-HW-1`](../../../empirical/mirror/real-repo-incidents-v1/HUMAN-WORKFLOW-PROTOCOL.md)（*注：真人评审协议未运行，现改用自动化[机检遥测](../../../empirical/mirror/machine-check-log-v1/RESULTS.md)且不测人类理解，人类支线标为「**不做**」而非「待做」*）。 |
| [`EX9`](../../../empirical/llm/real-llm-gpu-followup/ERRATUM.md) · **L2** | 零 GPU 离线确定性重放验证 36/36 raw `ckpt_XX_raw.json` 与 12/12 runs 数值一致，同时修复缺键兜底与 `* 2` 重复计数（`EX9_S1` `n_steps: 12 → 6`、Wilson 上界 `0.2425 → 0.3903`、`EX9_S2` `0/36`、`e = 75/128`）。 | **守界工具链防漩涡与计量审计（S1/S2 治理侧）**：直接示明评估脚手架的 `* 2` 重复可在非零漏检流上**伪造虚假 `ONLINE_REFUTED`**（对应 Engine A 校准型误报触发漩涡之风险），属冻结测量与离线审计收口。 |
| [`LA4 Stage B`](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md) & [`PRE-GPU-GATE-ADDENDUM`](../../../empirical/llm/deconfound-audit-v1/PRE-GPU-GATE-ADDENDUM.md) · **L8** *(旁证 `AD1` **L7**)* | `LA4B` 缺 `NotTold_UnsharedBay` 对照臂，已撤回 `sensitivity_bay` 过强归因（[`DE-25`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L132)）；v2 预检阻断 `EX2 v2`（`KILLED_FOR_GROUNDING`）与 `EA v2`（`HOLD`），`LA4 B5` 其后经 Ren 授权[实跑](../../../empirical/llm/deconfound-v3/RESULTS.md)，两个模型均为 `INCONCLUSIVE`，归因仍未定。 | **因果辨认方法学壁垒**：`LA4` 约束因果归因（停追无奖选项 $\neq$ 学会关切），`AD1`（`0.883 vs 0.958`）约束复杂护栏必须正面击败 `B5c_provenance_only` 基线；二者**不是** `独 ⊭` 规范独立性的直接证明，而是全架构的经验护栏纪律。 |

---

## 5. Phase 1 五路协作综合（各路实证的接口对齐与共鸣）

五条并行线在共享留言板上形成了**高度互补、互相纠错**的接口实证（原留记的五处 `H_b^due` Lean-vs-Python 有限迹宽容差现已全部收紧闭合，并显式标定有限态吸收自环开关 `allow_discharged_sink_self_loop`）：

1. **Lean 两侧底座已齐备（均已通过 `#[]` 零 `.injEq` 例外核验与 Astra 审查）**：
   - [`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean)（`@skeleton-lean` 提交 `8cda07f49ab92ae3d2f705f8150fa55dd241d6cc`，240 声明全过无 `.injEq` 例外 `#[]` 核验，`check_architecture.py` 退出 0，`#43` 已 VERIFIED）：提供 `BoundarySystem`、`ObsChannel`、`ObligationSpec`（含 `dischargedNotOutstanding`、`triggerTime` 与 `triggerLeClock`）/`dueFloor`（`H_b^due`，要求单位时钟步 `clock t = clock s + 1` 与未履行期间严格不变截止期 `deadline b t = deadline b s`）、`obsPreserves`（`K_Z`）、`obsViable`（`V^obs`）、`obsFreedom`（`F_k^obs`）、`PersistentCompat`（`W_R`）、`landedCatchSurveyRestoresPersistentCompat`（含 `K_{V^obs}` 强见证）与 `Rect`/`ProdPerm`（含 `rectangularExactFactorIff` 及 `(_a₀ : ∀ i, ActI i)` 非空守卫）。
   - [`ShengshengDynamics.lean`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)（`@dynamics-lean` 提交 `dd5caf9ecb32e58d1eeac5684e9dbc3dc7c794a0`，430 声明全过无 `.injEq` 例外 `#[]` 核验，`check_architecture.py` 退出 0，`#52` 已 VERIFIED）：提供 `BurdenDynamics`、`eventualLossIffWriteClosure`、`durableSurvivalIffAirGapCut`、`matchedFeedbackCutVortexIff`、`guardVortexFourStepLoop` + `guardFourthEdgeAddsGrowth`（有第 4 条边时，`adverseClassification` 的负担从第 5 步起严格更大）+ `observedDissent`/`guardZeroDissentConcreteWitness`（异议压制直接绑定负担违约）、`SafeNext`（已含 `∃ Y, Next X a Y` 串行性守卫）、**非循环定义**且带 `k ≤ n` 步数索引 `VoluntaryReach` 链路见证的 `VoluntaryRepairIn` / `voluntaryRepairReachesDurableGoal` / `voluntaryRepairKeepsFloorReachesCut`、`concreteZeroPenaltyRefusal`、`uniformStoppingIff`、`optimalSafeStop`、`PerfectRecall`、`fishingLogPerfectRecall`、`landedCatchConservationSeparation` 以及原生 `BestSafeShock` + 真实 `LandedCatch.surveyAt 1`/`surveyAt 2` 冲击代价 `robustnessPriceEq`。
2. **三路独立印证出的「`PerfectRecall` 缝」**：
   - `@skeleton-lean`（#15）解释 `ObsNext` 在 `Range S` 上隐式携带**轨迹级信念精炼**（相当于完美回忆，使 `surveyAt 1` 后两湖保持单点直到第 4 网）；
   - `@dynamics-lean`（#13）证出 `uniformStoppingIff` 与 `robustnessPriceLe` **本质依赖 `PerfectRecall h`**（并用 `fishingLogPerfectRecall` 兑现）；
   - `@thermometer-ops`（#11）在有限状态格中直接碰壁验证：若 `catch >= 2` 格忘掉第 1 网普查结果，记忆缺失格就会把大湖重新并回小湖而跌出 $W_R$！
3. **运营温度计与审计闭环（基线 `5fc7e7577a116806f4fd33450f7f4b2c9003149d` `#48` 已 VERIFIED；`H_b^due` 五处宽容差已于温度计加固收口）**：
   - `@thermometer-ops` 基线与 `@thermometer-harden` 加固后的 `mirror/shengsheng_thermometer.py`（11/11 单元测试在 `python3 -B -O` 下通过）：强制跨不可分辨世界检查自愿停机向量一致性、单元格级候选可达性、`V^obs`/`W_R` 合规性、严格字符串权利类型校验、修正 `LandedCatch` 物理夹具、拆分 `H_b^due` 模型合法性与策略合规性、支持同承载者多义务键（含类型标签与空串拒止）与放电截止期不可变、强制矛盾迹失败闭合（`FEILI`）、以及拒绝 `NaN`/`Infinity` 与强制校验 `MIR-RRI-2` `freeze_sha256` 与 `gates` 键。
   - **已收紧闭合 Lean vs Python 五处 `H_b^due` 宽容差并显式标定有限态语义**：对照 `ShengshengSkeleton.ObligationSpec`/`ObligationProcessValid`——① `dischargedNotOutstanding`：全态（含无时钟/`discharged_at`/缺字段路径；且 `V^obs` 因对缺边单调，故候选可达或目标态的 `FEILI` 矛盾、硬底与 `V^obs` 违例、到期/早于触发/非一致放电及已判违例的转移边〔含缺端点时钟时的无时钟转移不变量、`clk_t == 0` 不可前置步、不完整状态上按完备键配对与逐承载者洁净度判删，以及缺字段不完整源态在 `discharged=None ∧ outstanding=False` 或 `discharged=None ∧ outstanding≠True ∧ discharged_at≠None` 时纳入 `discharged_s`〕均优先于非目标或无关状态缺时钟、缺记录、重复键之 `WEI`；而 `CANDIDATE_EXITS_W_R` 判定（`c ∈ W_R ∧ chosen ∉ K_{W_R}(c)`）对缺边不单调，故 `phase2_incomplete_result` 之 `WEI` 置于 `4a` `V^obs` 之后、`4b` `W_R` 之前以防对不完整模型误判 `CANDIDATE_EXITS_W_R`，同时不影响实际单元的 `required_rights_by_cell/state` 额外未知键与 `UNMAPPED_CANDIDATE_POLICY_CELLS` 均置于 `W_R` + `CANDIDATE_EXITS_W_R` 之后、且 `INCOMPLETE_ORDINARY_ACTIONS` 对 `perpetual_wait_detected` 保持候选策略隔离）拦截 `discharged=True ∧ outstanding=True`（`DISCHARGED_AND_OUTSTANDING_CONFLICT`、`h_eff_by_state[st] = False`、`FEILI`），并禁止 `discharged=False` 时附带非空 `discharged_at`；② 严格截止期不变（`d_t == d_s`）：未履行期间同时拦截 `d_t > d_s`（`DEADLINE_RESET_VIOLATION`）与 `d_t < d_s`（`DEADLINE_MUTATION_VIOLATION`）；③ 严格单位时钟步（`clk_t == clk_s + 1`）与显式开关 `allow_discharged_sink_self_loop: bool = True`（亦可通过 `evaluate_shengsheng_boundary` 顶层或 `compatibility_spec` 传入）：默认仅当源态所有启用动作均纯自环回 `st`（态级吸收汇）、零未履行义务（`not outstanding_s`）且至少有一项且全部义务均已 `discharged` 时，才允许 `clk_t == clk_s` 并在 `discharged_sink_self_loops` 中透明上报（含 Phase 2 后早退 `WEI` 返回，永不静默），其余一切转移或 `allow_discharged_sink_self_loop=False`（含缺表自环）时强制 `clk_t == clk_s + 1`（`clk_t <= clk_s` 报 `PERPETUAL_WAIT_STALLED_CLOCK`/`STALLED_CLOCK_AFTER_DISCHARGE`/`LATE_OR_INCONSISTENT_DISCHARGE`，`clk_t > clk_s + 1` 报 `NON_UNIT_CLOCK_STEP`）；④ `dischargedStable` 全态核验：移除 `if not outstanding_s: continue`，对有 `obligations_by_state` 的每个状态检查后继时钟存在性、单位时钟步及每条已履约义务的保留、`discharged=True ∧ outstanding=False`、`d_t == d_s`、`trigger_time_t == trigger_time_s` 及 `discharged_at` 不可变/不可删/不可后补（`DISCHARGED_AT_MUTATION_VIOLATION`/`SILENT_DISCHARGED_DELETION`/`UNDISCHARGE_OR_REGRESSION_VIOLATION`），并在提供候选策略时按候选可达状态与 `invalid_obligation_edges` 隔离不可达违例；⑤ `trigger_time` + `triggerLeClock` + 不变性：强制每条义务提供非负整数 `trigger_time`（缺失/`None` 报 `INCOMPLETE_OBLIGATION_RECORD` `WEI`），全态核验 `trigger_time ≤ clock`（`TRIGGER_TIME_AFTER_CLOCK` `FEILI`，与缺 `outstanding`/`discharged` 时的 `clock >= deadline` 及无时钟的 `discharged_at < trigger_time`/`discharged_at > deadline`/`trigger_time ≥ deadline` 均先于缺项早退；提供 `discharged_at` 时校验 `trigger_time ≤ discharged_at ≤ deadline` 与转移期 `clk_s < discharged_at ≤ clk_t ≤ deadline`）及每步 `trigger_time_t == trigger_time_s`（`TRIGGER_TIME_MUTATION_VIOLATION`）。
4. **古典《文》映射与审计闭环（[`WEN-BRIDGE-MAP.zh.md`](WEN-BRIDGE-MAP.zh.md)，`a3a149b530d9ca207e3da965d9a784c887bb443e`，`#45` 已 VERIFIED）**：
   - `@wen-bridge` 已将 §2.3 停机草案改写为无循环递归构造 `min_agree_bound` / `optimal_stop_policy`（匹配 `ShengshengDynamics`）并修正 `列表归` 目标宇宙 `1`，§2.2 补入 `xNoEdge`（$E = \varnothing$）匹配反事实，并与两份实测台账精确对齐（`.wen4` `148/256` `RelationalSkeleton`、`24/256` 模板、`9.11%` 丢弃子句（`368/4,038`，含 `338 noop + 30 skipped`）、`482` 次回落：`352 var + 56 field = 408` 读零与 `74` 次其他回落）；Phase 2 最稳妥桥接方案为 `wen/proofs/ShengshengFromWen.lean`（走 [`RepairFromWen.lean`](../../../wen/proofs/RepairFromWen.lean) `Guard.reach` 路线），而 [`Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L164) 与 `独不推义` 因 `Common.runC` 结论/前提映射约束仍保留为 `native_counterpart`（除非转入 `wen/proofs/` 或重塑导出对）。

---

## 6. Phase 2 `formal/Dao/Alignment/ShengshengBoundary.lean` 精确工程与定理规格

### 6.1 极简导入图与注册表义务（防 `DE-07` 与 `check_architecture.py` 违例）

Phase 2 的 `formal/Dao/Alignment/ShengshengBoundary.lean` 严禁做成导入 12 个模块的大杂烩。**基础导入只从已通过零公理核验的两个底座和核心接口起步，其余模块仅在某条交叉定理真正消费其符号时按需导入**：

```text
Dao.Alignment.ShengshengBoundary          (严格 #[] 零公理，零 .injEq propext，零 Mathlib/Lean)
├── Dao.Alignment.ShengshengSkeleton      (Half I: BoundarySystem, H_b^due, F_k^obs, W_R)
├── Dao.Alignment.ShengshengDynamics      (Half II: BurdenDynamics, B_n, uniformStoppingIff, PerfectRecall)
├── Dao.Core.Handoff                      (Range, Channel, observed, enabledIff)
├── Dao.Core.LandedCatch                  (State, fleet, fishingLog, auditReach, safeBound, safeStop)
└── [按定理消费按需追加]
    ├── Dao.Alignment.TimelyObservation   (仅服务 P1 定理 erosionRefutesTimelyCorrection)
    ├── Dao.Alignment.CompoundingLockIn   (仅服务 P1 定理 erosionRefutesTimelyCorrection)
    └── Dao.Core.Composition              (仅服务交叉不可通约/偏好分离附加推论)
```

- **绝不导入**：`Dao.Alignment` 桶文件、四个 Mathlib 模块（`ProjectedReport`、`Mechanistic`、`CoGovernance`、`ReflectiveAgency`），以及任何未被具体定理体直接消费的模块。
- **Phase 2 合入时必须同步更新的 5 处注册点**（比照 [`CORE-ARCHITECTURE.zh.md`](CORE-ARCHITECTURE.zh.md#L204) 补全此前遗漏的 `core-isolated/lakefile.toml`）：
  1. [`formal/layers.toml:5`](../../../formal/layers.toml#L5)：将 `Dao.Alignment.ShengshengSkeleton`、`Dao.Alignment.ShengshengDynamics`、`Dao.Alignment.ShengshengBoundary` 加入 `zero_axiom_modules`；
  2. [`formal/core-isolated/lakefile.toml:13`](../../../formal/core-isolated/lakefile.toml#L13)：将三者加入 `DaoZeroAxiomDomains.roots`；
  3. [`formal/Dao/Alignment.lean`](../../../formal/Dao/Alignment.lean#L1-L13)：导入三者并更正模块计数说明；
  4. [`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)（*原 `#L2521-L2549`，现已重构并收敛至 200 行*）：加入 `expectedModules` 与 `zeroAxiomDomains`；
  5. [`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)（*原 `#L2651-L2671`，现已重构并收敛至 200 行*）：为三模块加上**零 `.injEq` `propext` 例外**的全声明 `Lean.collectAxioms` 扫描，并增加关键跨半部定理的 `#guard_msgs in #print axioms` 检查。
- **构造性编码铁律与 `layers.toml` 注记**：严格采用 `Persistence.Gfp` 原理、`Unfolding.Trace` 见证、`Handoff.enabledIff`、**`Handoff.observed` 与 `ShengshengSkeleton.ObsNext` 之间显式的外延 `Range` 等价传送引理**（`∀ s, X.mem s ↔ Y.mem s`，并显式证明算子保持该等价，不偷假定结构相等）、显式 `List` 与布尔判定器、复用 [`Arithmetic.natMin`/`natMax`](../../../formal/Dao/Core/Kernel/Arithmetic.lean#L312-L381)、保留 `FiniteLog.exactRange` 稳定性前提、且绝不把 `Nonempty (AirGapCut ...)` 当作可执行证书抽取。按 [`formal/layers.toml:7-13`](../../../formal/layers.toml#L7-L13)，`Dao.Core.Meta` 保留允许的传递 `Lean` 元数据导入，而 `ShengshengBoundary.lean` 本身不直接导入 `Lean`/`Mathlib`，其全部数学声明须逐项通过零 `.injEq` `propext` 例外的 `Lean.collectAxioms = #[]` 核验。

### 6.2 Phase 2 真正新增的跨半部适配器与核心定理（6 项 P0 + 1 项 P1，诚实分清“已有成果”与“Phase 2 新功”）

> **诚实增量核算（防 `DE-02` / `DE-30` 通胀）**：`ShengshengDynamics` 已完成 `uniformStoppingIff`、`landedCatchConservationSeparation` 与 `4 → 0` 冲击数值验证（`BestSafeShock`），`CompoundingLockIn` 与 `TimelyObservation` 也已各自完备。因此 Phase 2 `ShengshengBoundary.lean` 的**真正核心新功**，不是把旧定理拼成大包，而是写出**连接物理渔业/停机植物、`Range S` 占据细胞、必保行动轨迹 $R_\ell$ 与 `uniformStoppingIff` 的正式适配器与外延传送**，并落地以下严格定理（彻底删除 `existingAlignmentUnificationBridges`）：

1. **[P0] `persistentCompatReductions`（`W_R` 统摄化约三引理）**
   - **内容**：基于 `ShengshengSkeleton.PersistentCompat` 证明：
     - `persistentCompatEmptyRightsIffObsViable`：$W_\varnothing(X) \leftrightarrow V^{\mathrm{obs}}(X)$；
     - `persistentCompatRightsAntitone`：$(\forall Y\, a,\, R_1\, Y\, a \to R_2\, Y\, a) \to W_{R_2}(X) \to W_{R_1}(X)$；
     - `persistentCompatOrdinaryMenuIffFreeForever`：若每个 `obsViable` 单元都至少有一条常规使能动作，则 $W_{O}(X) \leftrightarrow F_\infty^{\mathrm{obs}}(X)$。
   - **价值**：不用口号，直接从同一定义证明 Half I 三层骨架只是 $W_R$ 随 $R$ 变化的一族切片。

2. **[P0] `notWriteClosureIffAirGapCut` & `ChannelBridge`（推广 `upstreamCut` 与物理负担适配器）**
   - **内容**：把 `ProjectedReport.lean` 原来私有的无 Mathlib 构造（现在在 [`DynamicWriteGraph.lean`](../../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L64-L80)） `shielded i := i = j ∨ WriteReach E i j` 提升为零公理引理 `notWriteClosureIffNonemptyAirGapCut`，提供 `Handoff.observed` $\leftrightarrow$ `ShengshengSkeleton.ObsNext` 外延等价传送，并在 `ShengshengDynamics.BurdenDynamics` 上接出「`Range S` 物理状态读数 `load : S → J → Nat` 与转移实现 `BurdenDynamics` 的适配器」。
   - **价值**：打通离散因果图、`Handoff.observed` 与 `ObsNext` 信念单元之间的类型桥梁，为零公理核去除重复证明。

3. **[P0] `requiredTraceRefutesCompatibility` & `unavoidableLossRefutesCompatibility`（修补后的 T1 失利交叉定理）**
   - **前提**：显式物理-信息适配器（`load : S → J → Nat`、受护通道集 `Guarded : J → Prop` 被独立包含于 $H$、实态轨迹可忠实提升至 `ObsNext`）。
   - **定理 3a（受护行动线违约）**：若存在一条从 $X$ 出发、每步所选动作均属于独立必保权利 $R$ 的有限物理轨迹，在某受护通道 $j$ 上于有限步违背 `load s j ≤ ceiling j`（例如由已确立的 `WriteClosure E D j ∧ ¬ D j` 诱发），则 **$\neg W_R(X)$**——即便系统仍可靠永久 `withdraw` 保住 $V^{\mathrm{obs}}(X)$。
   - **定理 3b（区分物理 `LosingAdv` 与 `Range S` 的不可避失利，合取结论防丢弃见证）**：严禁把 `Range S` 混同为物理 `LosingAdv`（在 `{s, t}` 交错动作反例中两者不等价）。合法形式取其一或并列（必须写成**合取结论**，否则左矢可忽略前提退化为 `¬ obsViable → ¬ PersistentCompat`）：
     - **物理传染路线**：`X.mem s → LosingAdv sys s → (¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X)`（经 `obsViableToPhysViable` 推出）；
     - **观测级路线**：在 `Range S` 上单独定义带明确良基进展见证的观测级失利算子 `ObsLosingAdv`，证出 `ObsLosingAdv X → (¬ obsViable sys ch X ∧ ¬ PersistentCompat sys ch R X)`。
   - **价值**：严格区分「还保得住安全性但失去了继续某实践的自由（$V^{\mathrm{obs}} \setminus W_R$）」与「连安全性本身都保不住（$\neg V^{\mathrm{obs}}$）」。

4. **[P0] `voluntaryRepairRestoresCompatibility` & 最小双通道严格匹配实验（修补后的 T1 修复定理）**
   - **抽象定理**：若可自愿到达的目标域 $G$ 满足由底层物理事实构造的**认证隔离（`AirGapCut` / 截断再捕获） + 残余守卫保持 + 非阻塞延续 + $R$-封闭**（不预先假定 `G ⊆ W_R`），则首先在定理体内构造出 $G \subseteq W_R$，进而得出：
     $$B_n^G(X) \Longrightarrow B_n^{W_R}(X).$$
   - **最小决断实验（必须同写于 `ShengshengBoundary.lean`）**：构造两通道系统（直压作用于中间通道 $i$；$i$ 失守传染受护终点通道 $j$；$H$ 仅保护 $j$ 避免 `E = ∅` 自身先越界；持续实践属于 $R$）。设置一次有真实代价的自愿修复切断 $E(i, j)$，与一个**共同起点皆保持 `V^obs` 可行、且共享完全相同的可用动作集、行动/修复代价、观测读数、直压 $D$、初容与必保权利 $R$、唯独不切断反馈边 $E(i, j)$** 的伪修复对照臂 $X_{\mathrm{sham}}$，从物理与图结构推导（绝不预设 `G ⊆ W_R`）并一次证明三式：
     $$X \in V^{\mathrm{obs}} \setminus W_R, \qquad B_1^{W_R}(X), \qquad \neg B_1^{W_R}(X_{\mathrm{sham}}).$$
   - **价值**：直面 `DE-24` 与 `DE-05`——用最小严格反事实把「真断开再捕获路径的生生修复」与「只补预算不切因果边的假修复」当场分开。

5. **[P0] `uniformStoppingCompatibilityIff` & `realizableStoppingVectorIff`（Half I $\leftrightarrow$ Half II 黄金适配器与统一主定理）**
   - **适配器（Phase 2 实质难点）**：在 `LandedCatch` / 有限世界停机系统上，正式建立 `fishingLog` / 历史等价细胞与 `Handoff.observed` / `ObsNext` 之间的轨迹同构（利用 `fishingLogPerfectRecall`、`haulPrefix`、`auditReach`、`safeBound`、`safeStop`），覆盖**穷举非空有限世界表 `worlds`**（$\forall w,\, w \in \mathrm{worlds}$）、可判定观测相等 `eqObs`、停靠后安全空转延续、物理前沿 $r(w)$ 与 `BestSafe` / `BestSafeShock` 精确对应（**$B(w) \ge 3 + d$**）、**仅对非空占据的初始第 0 轮观测纤维分条件** $X_0(o_0) := \{w \mid h_w(0) = o_0\}$（$\exists w \in \mathrm{worlds},\, h_w(0) = o_0$），并将输出下界 $\ell(w)$ 译为「仍在海上时激活、已停靠后失活」的权利谓词 $R_\ell(X, \mathrm{haul}) \iff \exists w \in X,\; s_w = \mathrm{fishing}\ r_w\ n \land n < \ell(w)$。
   - **核心等价**：
     $$\bigl(\forall o_0,\ (\exists w \in \mathrm{worlds},\ h_w(0) = o_0) \to W_{R_\ell}(X_0(o_0))\bigr) \iff \forall w\, v,\quad h_w(r(v)) = h_v(r(v)) \Longrightarrow \ell(w) \le r(v) \iff \exists \pi,\; \text{一致实现 } \forall w,\, \ell(w) \le k_\pi(w) \le r(w).$$
   - **联合向量与最大化分离**：同步接入耦合可达充要定理
     $$\operatorname{Realizable}(k) \iff (\forall w,\, k(w) \le r(w)) \land (\forall w\, v,\, h_w(k(v)) = h_v(k(v)) \to k(w) \le k(v))$$
     与严格偏好下最大安全向量耗尽对应储备余量（$k_{\mathrm{fine}}^* - k_{\mathrm{coarse}}^* = s_{\mathrm{coarse}}^* - s_{\mathrm{fine}}^*$）。

6. **[P0] `shockMovesDecisionBeforeSurvey`（经由 $W_{R_\ell}$ 适配器接入两湖 $4 \to 0$ 冲击崩塌）**
   - **内容**：通过定理 5 的适配器把 [`ShengshengDynamics`](../../../formal/Dao/Alignment/Theory/VortexAndRepair.lean)（`dd5caf9e`）已证的 `BestSafeShock` 两湖结果（$B \in \{4, 7\}$、$H = 4$、`surveyAt 1`、$d = 1$，$B(w) \ge 3 + d$）直接映射为 $W_{R_\ell}$ 兼容域的坍缩定理：当 $d = 0$ 时 $W_{R_{(1,4)}}(X_0)$ 成立；当引入 $d = 1$ 时虽大湖物理上限仍为 $3$，因小湖须在计数 $0$（`surveyAt 1` 之前）收船，任何需求 $\ell(\text{大湖}) \ge 1$ 立刻使 $W_{R_\ell}(X_0)$ 失效（一致安全产出上限从 `4 → 0`）。
   - **价值**：用一个零外部公理的完整闭环，证明物理冲击、观测时点、必保权利与兼容域四者互相牵动。

7. **[P1] `erosionRefutesTimelyCorrection`（带完整假设的跨模块消费桥梁）**
   - **内容**：消费 [`CompoundingLockIn.bearerRevisionDeadline`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean#L553) 与 [`TimelyObservation.agencyShortfallRefutesCorrection`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean)，在全部严格前提下（`0 < drain`、`0 < revCost`、`revCost ≤ initAgency`、非空占据细胞见证 `hs : Cell B q z s`、预算上界 `e.agency s ≤ erodingAgency initAgency drain t`、以及可行纠偏最小代价 `∀ a, OK s a → revCost ≤ e.probeCost + e.actionCost a`），证出只要 `revisionDeadline initAgency revCost drain < t`，则：
     $$\neg \exists \pi,\; \operatorname{TimelyContingentCorrection}\ B\ q\ OK\ z\ e\ \pi.$$
   - **价值**：补全缺口后使两个既有 `Dao.Alignment` 模块真正形成函数级前输出喂后前提的因果接力（不冒充全新理论）。

### 6.3 Phase 2 硬停机标准（防 `DE-14` 元过家家）

当且仅当以下五项条件同时满足时，**本轮 `ShengshengBoundary` 核心形式化立即冻结收口**，不再裂生影子 `.lean` 或无止境扩例：

1. `ShengshengBoundary.lean` 编译通过上述现役核心规格（**6 项 P0 + 1 项 P1**，剔除任何依第 5 条正式退场的冗余项，且完成 5 处注册表更新），全模块通过**零 `.injEq` `propext` 例外**的严格 `#[]` 公理扫描与 `check_architecture.py`；
2. 至少一例在**完全相同**的转移、传感器与权利下给出 **P0-3 / `W_R` / `uniformStoppingIff` / `shockMovesDecisionBeforeSurvey`** 的贯通证明（改变物理冲击 $d$ 或观测通道或权利 $R$ 直接改变兼容/产出答案）；
3. `mirror/shengsheng_thermometer.py`（及 `WEN-BRIDGE-MAP.zh.md`）通过 `@verifier` 终审并锁定对应测试；
4. Phase 2 完成后跑通 [`cutover_verify.py`](../../../wen/scripts/cutover_verify.py) 全量门禁；**本轮明确延后/不做**：不在 `ShengshengBoundary.lean` 强行绑定 `AuditRecord` 与 `WireNodeCert`、不展开未定型的动态去中心化 `Rect_q` 策略合成、不写脱离反事实更新对照的泛化 4 步校准叙事、不扩写 `DualCommons` 或强制迟滞控制器。
5. **反 `DE-14` 局部与整机证伪停机规则**：
   - **局部退场**：若在 Phase 2 实作中发现某条适配器或桥梁实际退化为既有定理的同义包装（无法在固定其余前提下产生独立区分），则**立即删除或收窄该条目，绝不另造辅助包装引理强行续命**；
   - **整机撤回**：若 `Range S` $\leftrightarrow$ `uniformStoppingIff` 核心适配器无法在不丢弃 `ObsNext` 串行性或 `#[]` 零公理约束的前提下非平凡成立，则**立即整机叫停并诚实撤回“$W_R$ 与 `uniformStoppingIff` 统合”宣称**，决不改换虚弱命题凑绿过关。
