# 「文」的完整拓扑与动力学图景：双层带纤维观察站点转移系统

> **日期：** 2026-12-17  
> **角色：** Wave 5 独立探索（`@topo-dynamics-picture`，严格独立于同波次文档）  
> **认识论与红牌纪律（[`AGENTS.md`](../../../AGENTS.md)、[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)）：**  
> 1. **零装饰性术语：** 本文彻底废弃 [`07-adversarial-critique.zh.md`](../../../history/design-archive/nature-of-wen/07-adversarial-critique.zh.md) 已击穿的伪几何修辞（光滑流形、切向曲率、切丛、度量张量、Morse 临界点、Grothendieck 纤维化、未定义伪度量 $\prod \lambda_k \to 0$）。所用的每一个拓扑与动力学概念（**有限观察划分拓扑、特化预序与 Alexandrov 开集格/Locale、离散站点上的层粘合与 Čech 单值化环戾、余代数标号转移系统**）均有精确数学定义与可操作判定后果。  
> 2. **三类认识论显式标记：** 全文严格区分 **`[已证]`**（`formal/Dao/Core/` 零公理 `Init` 定理，附精确符号名）、**`[精确数学模型]`**（经 [`SYNTHESIS.zh.md`](../../../history/design-archive/nature-of-wen/SYNTHESIS.zh.md) 与 [`NATIVE-WEN-BLUEPRINT.zh.md`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md) 确立的构造规范，尚未全部写成零公理 Lean 定理）、以及 **`[不可自动化的外部边界]`**（数学或实证证明无法由符号系统内部自封闭完成之处）。

---

## 零、统一核心对象：为什么七种现象出自同一套结构？

「文」之所以在以往多代设计中被割裂为互不咬合的碎片（静力学核 vs 动力学栈 vs 回执账本），根本原因在于未能把「观察拓扑」「层粘合站点」「局部作用域」和「世界不可逆转移」放进**同一个带纤维数学对象**里。

剥去所有拟人化或微分几何装饰，「文」作为一个完整拓扑动力学系统，本质上是如下**双层带纤维观察站点转移系统（Two-Layer Fibered Observation-Site Transition System）** $\mathfrak{W}$ `[精确数学模型]`：

$$\mathfrak{W} = \Big(\,\underbrace{(W, \text{Act}, P_{\text{world}}, D)}_{\text{世界执行层与容许轨迹}},\;\; \underbrace{(\text{Epi}, F, \text{ScopedState})}_{\text{认识承诺与临时透镜层}},\;\; \underbrace{(\pi, \tau_\pi, \Omega(\mathcal{P}))}_{\text{双观察拓扑与开集格}},\;\; \underbrace{\mathcal{C}_{\text{site}}}_{\text{交叠覆盖站点}},\;\; \underbrace{\mathcal{T}_{\text{key}}}_{\text{四元组键控算子}}\,\Big)$$

把这五个分量拧成活系统的中心规则只有三条：
1. **态分两层，永不混同：** 完整载体为 $\Sigma = W \times \text{ScopedState}(\text{Epi}, F)$。物理世界层 $W$ 按标号关系转移系统 $P_{\text{world}}$ 不可逆演进；认识层 $\text{ScopedState}(\text{Epi}, F)$ 在不动世界 $W$ 的前提下执行聚焦、回溯与反事实试探。
2. **表面「文」流不是状态本身，而是读出映射与键控算子的投影：** 观察层通过有限表面投影 $\pi : \Sigma \to Q$ 读出当前所见，在底空间上诱导出非 $T_0$ 的**观察划分拓扑 $\tau_\pi$**；跨句非树绑定则在文本/声明跨度上铺设离散站点 $\mathcal{C}_{\text{site}}$，以**局部截面在交叠处能否粘合**决定全局一致性。
3. **演化就是站点与拓扑本身的合法改写：** 当外部世界碰撞劈开当前 $\tau_\pi$ 的不可分纤维时，系统通过「解字（恢复已有更细开集）、开维（附挂局部相依纤维并重验站点粘合）、凝结（在因果等价商上压缩重复交集）、退（从活动站点中撤除已证伪覆盖）」改变 $(\tau_\pi, \mathcal{C}_{\text{site}})$ 本身。

下面逐一展示：必需的七个核心面向如何全部从这套**同一系统 $\mathfrak{W}$** 中自然长出，彼此咬合而无一丝缝补。

---

## 一、底层空间与开集：近邻、开邻域与聚焦的操作定义

在讨论任何「形状」之前，必须先说清空间中的点、开集与邻近关系究竟是什么。这里有**两枚相互对偶、各有明确操作含义的真实离散拓扑**（零微分流形假设）：

### 1.1 第一枚拓扑：由观察投影 $\pi$ 诱导的划分观察拓扑 $\tau_\pi$ `[已证]`

设 $X \subseteq \Sigma$ 为状态集合（或 $D \subseteq \text{Run}(P_{\text{world}})$ 为容许轨迹集合），$\pi : X \to Q$ 为任意有限观察/前缀/摘要读出映射（仓库中分别实例为 [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71) 的 `prefixOf T : Tr → Q`、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L302) 的边界摘要 `face : S → Q`、[`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L308) 的 `C.token : S → Code`、以及 [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L121) 的 `extract : S → Q`）。

由 $\pi$ 的核等价关系 $x \sim_\pi y \iff \pi(x) = \pi(y)$ 在 $X$ 上自然生成**观察拓扑（Observation / Partition Topology）**：
$$\tau_\pi := \big\{\,\pi^{-1}(V) \;\big|\; V \subseteq Q\,\big\} = \big\{\,U \subseteq X \;\big|\; \text{Closed}(\sim_\pi, U)\,\big\}$$
此处 $\text{Closed}(\sim_\pi, U)$ 正是 [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L36) 中的模态封闭定义 `∀ x, U x → ∀ y, π x = π y → U y`。对一般语境族 `live : C → X → Prop`，其**特化预序（Specialization Preorder）**正是 [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L312) 的 `ContextDominates live x y := ∀ c, live c x → live c y`，对称化为 `ContextEq live x y`。

由此，三个拓扑概念在 $\tau_\pi$ 下获得**零歧义的操作定义**：

| 拓扑概念 | 在 $\tau_\pi$ 中的精确数学定义 | 在「文」中的操作咬合力（能算什么、挡住什么） |
|---|---|---|
| **点（Point）** | 完整状态 $x \in X$ 或容许运行轨迹 $r \in D$ | 一次真实发生或待判定的完整处境（通常不能被 1D 字流完整写尽） |
| **开邻域（Open Neighborhood）** | 包含 $x$ 的 $\tau_\pi$-开集 $U = \pi^{-1}(V)$；极小开邻域即**纤维** $\text{Nbd}_\pi(x) = \pi^{-1}(\pi(x))$ | 仅读取表面投影 $\pi(x)$ 即可在命题层精确表达的条件，是否可计算另问（`readsOffIffFibers`，[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L331) `[已证]`） |
| **近邻 / 不可分性（Nearness）** | $y \in \text{Nbd}_\pi(x)$，即 $\forall U \in \tau_\pi,\; x \in U \implies y \in U$（记为 $x \sim_\pi y$） | **绝非 $\mathbb{R}^n$ 中的欧氏距离小！** 而是**当前观察窗无法分辨**：$\tau_\pi$ 一般**非 $T_0$**，同纤维内的两个不同真实处境 $x \neq y$ 在所有 $\pi$-闭证书下行为完全一致 |
| **精化 / 聚焦（Refinement / Focusing）** | 用更细投影 $\pi_{\text{fine}}$ 替代 $\pi_{\text{coarse}}$（满足 $\pi_{\text{fine}}(x)=\pi_{\text{fine}}(y) \Rightarrow \pi_{\text{coarse}}(x)=\pi_{\text{coarse}}(y)$） | 拓扑包含 $\tau_{\text{coarse}} \subseteq \tau_{\text{fine}}$，极小开邻域收缩 $\pi_{\text{fine}}^{-1}(\pi_{\text{fine}}(x)) \subseteq \pi_{\text{coarse}}^{-1}(\pi_{\text{coarse}}(x))$。重复旧读数时可取等号。若旧窗有一对同读异答、新窗能精确读出该问题，则这一对被分开，拓扑才可据此判为严格变细。见[《先进》的四处答语](../../notes/WEN-COMPOSITION.zh.md#topology)（`wideningRefinesSeparates`，[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L287) `[已证]`） |

### 1.2 第二枚拓扑：承诺与前提精化偏序上的 Alexandrov 开集格（Locale）`[已证]`

不仅状态空间有 $\tau_\pi$，**陈述与前提条件自身**也构成真正的拓扑格（Locale / Frame）：
- 在前提约束侧，[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 定义了开放前提纤维 `PrecondFiber I` 及其反单调精化偏序 `fine.refines coarse`（即 $\text{Dom}(\text{fine}) \subseteq \text{Dom}(\text{coarse})$）。每施加一条新限定 `base.and extra`，就执行一次开集交集缩小容许域（`precondFiberAddConstraintRefines`，`[已证]`；在切片族上对应 `sliceIntersectionMonotone`，[`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L110) `[已证]`）。
- 在信息阶段/直觉主义可证性侧，任意偏序集 $(P, \le)$ 的**向上封闭子集（upsets）**构成标准的 **Alexandrov 拓扑**（开集即满足「一旦在阶段 $w$ 确认成立，则在一切后续精化 $w' \ge w$ 中仍成立」的命题），且所有 Alexandrov 开集组成一个完备 Heyting 代数（Locale）。[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 中的 **`HeytingFive`** 正是 $V$-偏序 $\{w_0 < w_1,\, w_0 < w_2\}$ 上的五元 Alexandrov 开集格 `[已证]`：它以 0 公理证明了**余积/覆盖分支 `分`（$\lor$）无法由 `{⊥, ⊤, ∧, →, ¬}` 定义**（`coproductNotDefinableFromNegAndProd` 与 `coproductNotDerivableInIpcFromNegAndProd`）。这从拓扑格论根部说明：为什么仅有交集聚焦（`∧`）与否定（`¬`）不足以表达「文」中的多分支覆盖与歧义停驻。

---

## 二、单步串行算子 `（Cover, w_t, Prior₀, Alt）`：观察/承诺空间上的键控转移

经 [`04-classical-text-anatomy.zh.md`](04-classical-text-anatomy.zh.md)（`B1/B3/B4`）与 [`08-slice2-admission-test.zh.md`](08-slice2-admission-test.zh.md)（24 则无括号原典 **`0/24` `定`**）击穿后，一个核心事实已由 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L33-L75) 以 0 公理钉死 `[已证]`：
- `bareStreamExactIffKeyIndep`：裸字流（对上下文键盲视的转移 `bare : S → W → S`）能复现 `runUnder step k s ws`，**当且仅当** `step` 本身与键 $k$ 无关。
- `ablationNotBareRepresentable`（及 `coverAblationSplits`、`priorAblationSplits`、`altAblationSplits`）：在三键模型 `(Cover, Prior₀, Alt)` 上，任删其一即坍缩分辨力，绝无可能由裸字流 $w_t$ 替代。

在统一系统 $\mathfrak{W}$ 中，单步串行步进不是函数 $S \xrightarrow{w_t} S$，而是作用于双层状态与站点之上的**四元组键控部分算子（Keyed Partial Transition Operator）** `[精确数学模型]`：

$$\mathcal{T}\big(\mathcal{C}_{\text{cover}},\; w_t,\; \text{Prior}_0,\; \text{Alt}(w_t)\big) \;:\; \Sigma_t \times \text{Site}_t \longrightarrow \text{StepOutcome}\big(\Sigma_{t+1} \times \text{Site}_{t+1},\; \{\text{定},\text{缺},\text{悖},\text{未}\}\big)$$

四元组的每一分量都在拓扑与动力学上扮演不可替代的角色：

1. **$\mathcal{C}_{\text{cover}}$（覆盖片区选择，`CoverSite` / `Span`）：**  
   在 1D 符号流上指定当前 $w_t$ 落入哪一张局部开片 $[lo, hi]$、与哪些相邻片存在重叠（决定断句拓扑，化解 `B1` `民可使由之不可使知之` 的断句先于词性问题）。不同的 $\mathcal{C}_{\text{cover}}$ 给出不同的站点结构，从而诱导不同的局部截面。
2. **$\text{Prior}_0$（背景前提与可见 `FaceId/PositId` 集）：**  
   选定演化的初始容许域 $D_0$、已有 `PrecondFiber`、以及可调度的已有定义面（化解 `B3` `CGG4 F5` 跨学派 `10/16 = 62.5%` 同字异核撞键）。拓扑上，$\text{Prior}_0$ 决定了**在 $w_t$ 作用之前空间上已经铺好哪些基础开集**。
3. **$\text{Alt}(w_t)$（槽位对比备选集）：**  
   显式指明当前语法/语义槽位上「本可出现却未出现的候选划分」（化解 `B4`《春秋》`郑伯克段于鄢` 的缺席对比）。在拓扑上，**仅给出肯定原子 $w_t$ 不足以确定它切掉了哪一块补集**；只有给定 $\text{Alt}(w_t)$（受控 `.wen1` 中区分为 `closed` 有限余积、`open` 带 `验` 设定域、`derived` 或 `not_applicable`），$w_t$ 对容许域的收缩才具有精确的补集边界。
4. **$w_t$（在前三者键控下的具体算子动作）：**  
   当 $(\mathcal{C}_{\text{cover}}, \text{Prior}_0, \text{Alt}(w_t))$ 均已就位时，$w_t$ 按子句语义分派为四类原子操作之一：
   - **前提收缩（`PartialOp`）：** 沿 `PrecondFiber.and` 收窄当前域，并按 `WallTaint.join`（[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) `[已证]`）单调累积四比特外墙印记 `{hasS2 验, hasS3 愿, hasU 闻, hasEff 运}`；
   - **焦点归并（`resolveFocus`）：** 在作用域深度与权重序 `(scopeDepth, weight)` 上扫描匹配候选（[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) `[已证]`）——唯一极大元落为 `.unique`（`定`），无匹配或同权平局绝不猜测、直接输出 `.openLocus`（`缺`，`focusResolveAmbiguousEmitsQue` `[已证]`）；
   - **作用域/透镜压弹栈（`ChartOp`）：** 对认识层 $\text{ScopedState}(\text{Epi}, F)$ 执行 `push`/`inner`/`pop`；
   - **世界落刀（`Cut`）：** 对世界层 $W$ 执行不可逆转移。
   - **零静默防线：** 若 $\mathcal{C}_{\text{cover}}$ 多解、$\text{Prior}_0$ 缺失或 $\text{Alt}(w_t)$ 未定，算子绝不静默丢词或回落读零（守 `DE-28`），而是停止推进并输出带见证的 `缺`（双边分裂）或带洞 `未` 余律（受 [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L121) `extractorBlindspotWall` 约束）。

---

## 三、`CoverSite` 与 `ScopedCharts`：非树层粘合 vs 嵌套局部拉回与有损前推

[`07-adversarial-critique.zh.md`](../../../history/design-archive/nature-of-wen/07-adversarial-critique.zh.md#L90) 揭露了早先文稿的核心冲突：`02` 击穿了通用 LIFO 栈，却又把 `LinSection` 和 `CoverSite` 无规则焊在一起。放到统一图景 $\mathfrak{W}$ 中，两者的数学位置**天然正交、绝不混岗**：

### 3.1 为什么主粘合结构必须是交叠站点 `CoverSite`，而不是 LIFO 栈？`[已证]`

[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L241-L264) 以 0 公理证明：
- `crossingSpansNotProperlyNested`：交错区间 `spanA = [0, 2]` 与 `spanB = [1, 3]`（抽象汉语中的「互文」「兼语」及跨句零回指）违反任何后开先闭树状嵌套 `ProperlyNested`；
- `constantMapMergesPositions`：把所有位置都映到同一个值的常映射，分不出位置 0、2 与其余位置。它没有用到上面的交错区间，也没有证明压平作用域必然制造 `FiberSplit`。

因此，跨句、跨子句的主关联结构必须是一张**离散 Grothendieck 站点 / 覆盖图册 `CoverSite Patch Point Val`**（[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) `[已证]`）：
- 每个片区 $k \in \text{Patch}$ 覆盖一部分点集 $U_k = \{x \mid C.\text{covers } k\, x\}$，带局部容许规则 `localValid k` 且满足**层局部性** `localRespects`（仅依赖片内取值）；
- 全局存在一致赋值 `GlobalGlue C` **当且仅当**存在两两重叠交集 $U_{k_1} \cap U_{k_2}$ 上严格一致的局部截面族 `CompatCocone C`（`globalGlueIffCompatCocone` `[已证]`），且全局粘合映射由局部图表选择器 `chartOf` 唯一拼出（`glueOfCompatCoconeUnique` `[已证]`）。
- **直白实质：** `CoverSite` 做的是**无序偏序/任意交叠图集上的层粘合（Sheaf Gluing）**，不要求任何括号或 LIFO 次序。前向顺序因果传递（如已由 `07` 纠正的《大学》`格物 → 物格 → 知至`）也只是沿着站点/状态链单调前移，而非栈隔离。

### 3.2 `ScopedCharts` 的真实角色：第二分量上的局部拉回隔离与商前推 `[已证]`

[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L267-L405) 的 `ScopedCharts` 精确把 LIFO 栈帧限定在认识层 $\text{ScopedState}(\text{Epi}, F)$（对应受控假设 `若…` 与临时透镜 `以…`）：

1. **`push mkFrame enter`（局部拉回 / 隔离进入）：** 把当前外层态存入栈帧 `mkFrame st.cur :: st.stack`，以 `enter st.cur` 进入内层图卡。定理 `outerFramesPreserved`（`[已证]`）保证内层任意有限串行步 `runInner` **完全不触碰外栈 `stack`**。
2. **`pop rollbackSeal`（精确逆回退）：** 由 `pushPopRollbackExact` / `pushPopRestoreExact`（`[已证]`）保证完美恢复压栈前的认识态，实现真正的「假设推演无副作用撤销」。
3. **`pop (lossyFaceSeal face embed)`（有损商前推，Pushforward onto Surface Face）：** 将内层演化结果通过边界投影 `face : S → Q` 压缩后嵌回外层 `embed (face inner)`。**在拓扑上，这就是把内层空间强制压进粗拓扑 $\tau_{\text{face}}$！** 定理 `lossySealCreatesFiberSplit` 与 `exactSealIffNoFiberSplit`（`[已证]`）以 0 公理证明：只要 `face` 把内层在下游谓词 $P$ 上相反的两个结果压成同一表面值，封口动作本身就制造出 `FiberSplit face P`（对应 [`MacroUnit.lean`](../../../formal/Dao/Core/Structure/MacroUnit.lean#L270) `ExactHorizon.fiberLift` 失灵及 [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L451) 跨视域触发 `lueGuardShiftReopensQue` 重开 `缺`）。

**两者衔接界面（`WIR-1` 边界纪律 `[精确数学模型]`）：** `CoverSite` 只能粘合**已经封口或位于同一闭合顶层片区的截面**，严禁跨过未弹出的 `scope push` 边界去粘合内栈临时变量（否则会击穿 `outerFramesPreserved` 的隔离保证）。

---

## 四、`FiberSplit` vs 局部可通・全局受阻和乐（Holonomy）：三类障碍的严格分家

在统一图景 $\mathfrak{W}$ 中，「表面看起来都顺，合起来却出事」实际上对应**三种在拓扑与类型论上截然不同的障碍**。把它们分清，就再也不会把「类型报错」误叫做「莫比乌斯和乐扭曲」：

### 4.1 障碍 I：单一商映射的纤维不可分（`FiberSplit` / `PrefixSplit`，`验 ⊭`）`[已证]`

- **数学结构：** 单一非单射投影 $\pi : X \to Q$（或前缀映射 `prefixOf T : Tr → Q`）诱导出非 $T_0$ 拓扑 $\tau_\pi$。存在 $x, y$ 落入同一极小开邻域 $\pi(x) = \pi(y)$，却有 $P(x) \land \neg P(y)$（`FiberSplit`，[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L103)；`PrefixSplit`，[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71)）。
- **核心后果：**
  - `splitRefutesExactCert` / `agreeRefutesClosedCert`：任何因子分解过 $\pi$ 的证书都不可能同时可靠且完备；
  - `splitPassesBad`：任何对容许安全类不误报的布尔警报 `alarm : Q → Bool`，必在某条不安全轨迹上保持静默；
  - `exactRange`（在 $P$ 满足双重否定稳定下）：精确前缀证书存在 **当且仅当** 当前视界 $T$ 上无 `PrefixSplit`。
- **本质：** 这里**没有环路、没有局部矛盾**，纯粹是观察拓扑 $\tau_\pi$ 的分辨率不够（开集太粗）。

### 4.2 障碍 II：局部处处可通、全局闭环无不动点的 Čech 单值化障碍（`CoverTwistHolonomy`）`[已证]`

- **数学结构：** 固定同一值域 `Val` 的离散站点 `CoverSite`（或 `HorizonAtlas`，[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) & [`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)）。它具有两个与障碍 I 完全不同的特性：
  1. **局部一切正常：** 每张片区均可赋值且无强迫（`LocalTriviality`），甚至**每一对**重叠片区都能找到局部一致的截面（`PairwiseOverlapConsistent`，由 3 片莫比乌斯圈见证 `mobiusPairwiseOverlapConsistent` `[已证]`）；
  2. **全局环路扭曲：** 沿着站点上一条首尾相接的局部转移链 `HolonomyChain A base base`（$c_0 \to c_1 \to \dots \to c_0$），把每一步的局部限制映射 $e_i.\text{step} : \text{Val} \to \text{Val}$ 复合起来，得到的**环路单值化映射（monodromy）** $h_{\text{loop}} : \text{Val} \to \text{Val}$ 满足 `Moves Eq loop.holonomy`——即**在 `Val` 上没有不动点**（$\forall v \in \text{Val},\; h_{\text{loop}}(v) \neq v$）。
- **核心后果：** `coverTwistHolonomyRefutesGlue` / `twistHolonomyRefutesGlobalSection`（`[已证]`）证全局粘合 `GlobalGlue` 不存在；`twistedAtlasRefutesFlatStaticXiang` 证局部截面族不存在平坦的语境无关摘要。
- **零修辞澄清：** 这在数学上是有限图/站点上的 **Čech 1-上同调 / 丛单值化无全局截面障碍**，**不需要任何光滑流形、切丛或高斯曲率**。

### 4.3 障碍 III：跨类型谓词偷换（Typed Predicate Drift，如《白马论》`B2`）`[精确数学模型]`

- 如 [`07-adversarial-critique.zh.md`](../../../history/design-archive/nature-of-wen/07-adversarial-critique.zh.md#L35) 所纠正，`白马非马` 并不存在「同一值域 `Val` 上闭环无不动点」的 `CoverTwistHolonomy`——它是在同一汉字 `非` 之下，把「内涵性质不等（`色 ≠ 形`）」和「外延集合包含（`White ∧ Horse ⊈ Horse`）」两个**不同类型签名的谓词**偷换衔接。在带类型核 `KERNEL-0` 中，这在第 4 步直接触发**判型拒绝 `Rejected`**，而不是站点环戾。把障碍 I（商拓扑太粗）、障碍 II（同值域环路单值化无不动点）与障碍 III（类型错位）严格分家，彻底杜绝了修辞混用。

---

## 五、不可逆 `Cut`：认识论受限 vs 缩小未来可达锥的物理转移

在双层乘积空间 $\Sigma = W \times \text{ScopedState}(\text{Epi}, F)$ 中，必须以钢印刻下一条不可逾越的边界：**「把话说窄 / 压栈试探」与「落刀改变世界」处于两个不同的坐标分量。**

1. **认识论限制（Epistemic Restriction）：**  
   `ScopedCharts` 的 `modalChartStep`（[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L307) `[已证]`）只更新第二分量 `ScopedState Epi F` 而令 $W$ 原封不动；`PrecondFiber.and` 同样只在认识约束格中收窄当前筛选范围。此类限制在语义上属于**可撤销检索**（`pushPopRollbackExact` `[已证]`）。
2. **物理/世界 `Cut`（Irreversible Transition Shrinking Future Reachable Cones）：**  
   `Cut` 驱动第一分量上的标号转移系统 $P_{\text{world}} : \text{Process } W\ \text{Act}$（[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L24) `[已证]`）。对任一世界状态 $w \in W$，定义其**未来可达锥（Future Reachable Cone）**：
   $$\text{Cone}^+(w) := \big\{\, u \in W \;\big|\; \text{Reach } P_{\text{world}}\ w\ u \,\big\}$$
   由 `Trace` 拼接传递性，任何一次不可逆世界迁移 $w \xrightarrow{a} w'$ 都迫使未来可达锥单调收缩：$\text{Cone}^+(w') \subseteq \text{Cone}^+(w)$。当某次 `Cut` 落入吸收域 `dead`（满足 $\forall a\, t,\; P_{\text{world}}.\text{step dead } a\ t \to t = \text{dead}$，故 $\text{Cone}^+(\text{dead}) = \{\text{dead}\}$）时，[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L225) 的 **`absorbingCutBlocksReturn`**（`[已证]`）直接证明 $\neg \text{Reach } P_{\text{world}}\ \text{dead alive}$。
3. **跨层模态不可挽回定理（`irrevCutEscapesRollback` `[已证]`）：**  
   [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L391) 证出：一旦 $W$ 坐标经过 `Cut` 跨入 `dead`，即便随后在认识层对 `ScopedState` 执行完美回滚 `pop rollback`，结果状态 `(dead, epi₀)` 的第二分量虽恢复原状，**第一分量仍死锁在 `dead` 且 `¬ Reach P dead alive` 永真**。
4. **时限竞争与工程锁：**  
   - 在时间轴上，[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 的 `CutAt` / `NoReturnAt` / [`monitorPlantEarlySavesVsBlindCollapse`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)（`[已证]`）给出离散竞争时钟：有效干预必须在临界截止步 $t < t_{\text{dead}}$ 前落定（`CutAt.turnInTimeIff` vs `CutAt.lateTurnFails`）。
   - 在 [`NATIVE-WEN-BLUEPRINT.zh.md`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md#L149) 中，这一结构落为两道防线 `[精确数学模型]`：`WIR-1` 对 `WorldToken` 实施**仿射单次消费**并禁止在 `scope`（`ModalCap::Rehearsal`）块内出现 `cut`；运行时强制经过 [`Prepared → Authorized → Submitted → Confirmed | Failed | Indeterminate`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md#L210) 四态机，并在桥设定事后失效时强制发出 **Post-Cut Impact Notice**。

---

## 六、跨主体收缩同步：1D 共享通道诱导公共商 vs 假共识

为什么内部结构完全异构的两个主体（如人与神经网络，或两个不同体系的推理者）必须通过 **1D 串行「文」流**协作？

### 6.1 同步的精确代数-拓扑机制：联合商重置（非度量压缩）`[已证]`

设主体 $i \in \{1, 2\}$ 各自拥有内部状态空间 $S_i$、在收到符号 $w \in \mathcal{W}$ 时的单步算子 $\text{step}_i : S_i \to \mathcal{W} \to S_i$、以及任务表面读出商投影 $q_i : S_i \to Z$。定义联合同步 `Synced step₁ step₂ q₁ q₂ ws` 为：无论双方从何种初始态 $(s_1, s_2)$ 出发，共同走完同一串词列 $ws : \text{List } \mathcal{W}$ 后，读出必落入同一点 $q_1(\text{foldl step}_1\, s_1\, ws) = q_2(\text{foldl step}_2\, s_2\, ws)$。

[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L93-L190) 以 0 公理完全刻画了这一现象（无需任何未定义的伪度量 $\prod \lambda_k \to 0$）：
1. **`syncedIffJointReset`（同步 $\iff$ 联合常值重置）：** `Synced` 成立 **当且仅当** 存在某个公共读出点 $z \in Z$，使得同一字流 $ws$ 把两边的整个状态空间都压进单点纤维 $q_i^{-1}(z)$（即 `ResetsOn step₁ q₁ ws z ∧ ResetsOn step₂ q₂ ws z`）。
2. **`resetWithSurjBridgeSynced`（先验桥接传播）：** 若存在保读出的等变满射桥 `Bridge step₁ step₂ q₁ q₂ h`（正是双方 `Prior₀` 对齐的数学形态），一侧的重置字即可自动诱导跨主体联合同步；反之，若双方 `Prior₀` 不兼容（如 `B3` 跨学派 `62.5%` 撞键），则此桥从一开始就不存在。
3. **`surjectiveStreamNeverSyncs` 与 `involutionNeverSyncs`（不可逆压缩是同步的必要代价）：** 若字流每一步都是满射/双射（如对合 `toggleStep` 或纯信息无损变换），且读出 $q_1$ 非常值，则**任何有限长度的字流都永远无法使两个主体同步！**  
   **操作结论：** 1D 串行协作之所以可能，正是因为语言算子通过**非单射的商压缩**把异构初始差异抹平进了一个低维公共商 $Z$。

### 6.2 同步的双生阴影：表面共识下的隐藏决策冲突（假共识）`[已证]`

然而，正如硬币的另一面，**同步所依赖的「商压缩」恰恰是假共识的温床**：
- [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L196-L211) 以极简模型 `sloganStep (s : Bool × Bool) _ := (true, s.2)` 给出 0 公理定理 **`surfaceSyncAllowsDecisionConflict`**：双方走过一句话后在公共投影 `Prod.fst` 上 100% 同步（`sloganSyncsSurface`，全落入纤维 `s.1 = true`），但若真正决定后续动作 `ok s a` 成败的是被商掉的隐藏维度 `s.2`，则同步纤维上依然发生 **`Response.conflict`**（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L819)），不存在单一公共决策规则 `Response.Shared`！
- 再对照 `Response.exactSummaryIffCommon`（[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L846) `[已证]`）：表面读出 $q$ 能普遍支撑下游行动选择，**当且仅当** $q$ 对所有相关区分都不存在 `FiberSplit`。
- **`preCutProbeRestoresShared`（决前探针恢复共识，`[已证]`）与其不可逾越的外部边界 `[不可自动化的外部边界]`：**  
  在跨过不可逆 `Cut` 之前（$t < t_{\text{dead}}$），引入能暴露 `s.2` 的正交探针把粗观察拓扑 $\tau_{\text{fst}}$ 精化为 $\tau_{(\text{fst}, \text{snd})}$，即可恢复 `Response.Shared`。**但是**（对照 [`07`](../../../history/design-archive/nature-of-wen/07-adversarial-critique.zh.md#L46) 与 [`09-slice3-blind-guardrail-test.zh.md`](../../../history/design-archive/nature-of-wen/09-slice3-blind-guardrail-test.zh.md) `SLICE3-BLIND-V1` `DEFEATED / STOP`），这只对**已知且已登记的候选维**自动有效；如果分岔藏在双方词表和静态规则均未曾预见的维度里（如 `B4` 缺席对比或 `S3-ADV-04` 封闭海湾载体外推），纯静态探针既无先知能力发现该轴，更不可借匹配 0 公理结构而签章 `GROUNDED`。

---

## 七、自反演化（`解字 / 开维 / 凝结 / 退`）：站点与观察拓扑自身的合法改写

现在，将演化机制放回同一张拓扑图里：**「演化回来」既不是无休止的局部打补丁，也不是仅在文本内部转圈的「文 → 文 → 文」过家家，而是外部现实碰撞迫使系统对 $(\tau_\pi, \mathcal{C}_{\text{site}}, \text{Codebook}, D_{\text{active}})$ 本身实施的四类精确拓扑手术**（同时严守「机器可证合法性」与「外部发现边界」的切割）：

### 7.1 四种演化的统一拓扑操作

1. **`解字` — 解除有损遮蔽，恢复站点内既有更细开集（Un-coarsening within Recorded Topology）`[已证]`**  
   - **拓扑机制：** 当过往为了计算效率或作用域封口而实施了商压缩（`lossyFaceSeal` 或 `CompiledToken`，导致 `cachedCompressionInducesAutomatedInattention`），使得原本存在记录中的更细切片被压扁在同一纤维内。`解字` 沿着记录在案的溯源映射把粗拓扑 $\tau_{\text{token}}$ 解封还原为更细的积划分拓扑 $\tau_{(\text{token}, \text{slice})}$。
   - **形式支撑：** [`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L686) **`decompressionRestoresLostDistinction`**（`[已证]`）证明解压缩直接恢复先前被抹平的区分。
   - **边界：** 仅当压缩/吞词历史有账可查时可机算判为 `解字`（如 [`NATIVE-WEN-BLUEPRINT`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md#L376) 案例 C2）；无记录则诚实报 `未`，绝不凭空编造旧切片。

2. **`开维` — 外部反例劈开全盲纤维，向观察拓扑追加局部新开集并重验站点粘合（Local Fiber Splitting + Site Re-Gluing）`[已证]` + `[不可自动化的外部边界]`**  
   - **何时必须开维：** 当**一切已有切片/开集**在两个状态 $(s_1, s_2)$ 上全部一致，却在存活判准 `Viable` 上正反分裂时，[`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L767) 的 **`allOldSlicesFailOnNovelSplit`** 与 [`novelDriftRefutesOldSlices`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L799)（`[已证]`）证明：在旧观察拓扑 $\tau_{O_1}$ 内部无论怎么重组，没有任何闭证书能同时可靠且完备。
   - **关键断环接口 `[不可自动化的外部边界]`：** 触发 `开维` 所需的区分性探针 `probe : S → Bool`（见 [`cachedInattentionSplit`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L814) 源码注释）**在一般情形下无法由旧系统内部无经典选择地构造**——它必须来自外部实验碰撞（如 `EBS-SNOW-CRAB-V1` 的 `11.304×` 存量坍塌，[`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)）或由人类/带 `闻` 标记的提议者引入并经受**预注册可输留出检验**（同领域悬而未凝上限 `3` 次，防 `DE-14` 本轮 epicycle，[`NATIVE-WEN-BLUEPRINT`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md#L221-L224) `[精确数学模型]`）。
   - **拿到 `probe` 之后的拓扑操作（`[已证]`）：**  
     - **局部纤维加细（非全局乘法扩张！）：** [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean#L669) 的 `openByProbe` 与 [`openByProbeOfAgreeWitness`](../../../formal/Dao/Core/Kernel/Openness.lean#L808) / `cachedCompressionOpensDimension`（`[已证]`）构建 `OpenDimExtension` $O_1 \to O_2$，**仅在碰撞等价类 `inSplitClass` 上生长相依纤维 `ULift Bool`**（其余类保持 `PUnit`，从而把新开集 $\{s \mid \text{probe } s = \text{true}\}$ 精确嵌入 $\tau_{O_2}$，严格细化 $\tau_{O_1} \subsetneq \tau_{O_2}$ 并击破 `SealingConstraint`）。
     - **三票站点重验（`CoverStageExpansion`）：** 因为加入新开集可能撕裂相邻片区的交叠兼容性，[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 强制在 $O_2.\text{State}$ 上重新检验 `CoverSite`：只有 `GluingOutcome.preserved cocone` 才通过 `coverStagePreservedCertifiesGlue` 准许升格，若新维引出 `CoverTwistHolonomy` 则由 `coverStageObstructedRefutesPromotion` 阻断静默升格；同时已有 `PrecondFiber` 经 `PrecondFiber.pullback` 保序拉回新阶段。

3. **`凝结` — 在因果等价商上把重复开集交集压缩为稳定新算子（Leverage-Gated Quotient Coalescence）`[已证]` + `[精确数学模型]`**  
   - **拓扑机制：** 当一条跨多片区/多开集交集的干预组合在多个**真正独立**的情境中反复出现时，将其收敛为一个新算子（`CompressionPoint`，[`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L194) `[已证]`），使原状态空间经由 `encode` 投向极小因果等价商（`minimalCausalQuotientUniversal` `[已证]`），同时保留零黑盒展开 `unfold` 与 `ModularWriteIsolated` 写入隔离。
   - **经济与拓扑门槛：** 不能制造零杠杆别名（`zeroLeverageAliasNotOptimal` `[已证]`），必须严格满足带 DAG 子项去重与显式非零漂移税 `c_drift` 的 `EarnsCoalescence`（[`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L220-L221)（`[已证]`，阈值充要见 [`coalescenceLeverageThresholdIff`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L367-L365)）+ [`NATIVE-WEN-BLUEPRINT`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md#L225) `[精确数学模型]`）：
     $$c_{\text{def}} + k \cdot c_{\text{ref}} + c_{\text{drift}} < k \cdot c_{\text{inline}}$$

4. **`退` — 从活动应用站点中退场失效覆盖与桥设定（Monotonic Chronicle Retirement）`[精确数学模型]` + `[实证锚点]`**  
   - **拓扑机制：** 当一条依赖桥设定（如 `BayTraj.balance` 的闭合假设）被外部回执驳斥为 `悖`（雪蟹 `11.304×`）或被新维替代时，系统执行 `退`：
     - **纯 `理` 条件定理完好保留**（在封闭海湾假设下仍然 `定`）；
     - 在核外**只增纪年账本**中，把绑定的 `ApplicationRecord (UseId)` 或失效覆盖标记为 `Retired(epoch, heir)`，**将其从现实容许应用站点 $D_{\text{active}}$ 中撤除**（收缩覆盖集而非篡改历史），并永久保留反例锚点以阻断跨会话幽灵复活（[`DE-18`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)）。

---

## 八、全景总图与三类认识论边界总表

### 8.1 七大面向合一的闭环结构图

```text
           [ 外部现实 World (P_world, Process/Reach) ]
             │                                  ▲
    ① 碰撞与回执 (ReceiptLedger:              ⑤ 不可逆 Cut (仿射消耗 WorldToken,
       Valid / Stale / 悖 / Conflict)           Cone⁺(dead)={dead}, irrevCutEscapesRollback)
             │                                  │
             ▼                                  │ (须在 CutAt t < t_dead 前触发决前探针)
 ┌──────────────────────────────────────────────┴──────────────────────────────────────────────┐
 │                双层观察拓扑与站点 (Σ = W × ScopedState(Epi, F),  τ_π,  Ω(P))                │
 │                                                                                             │
 │  ② 单步四元组算子: (C_cover, w_t, Prior_0, Alt(w_t)) ──► {定 / 缺 / 悖 / 未} (零静默丢词)     │
 │         │                                                                                   │
 │         ├──► ③ CoverSite 层粘合 (非树交叠 CompatCocone ⇔ GlobalGlue)                         │
 │         │         └── 障碍 II: 局部可通但闭环单值化无不动点 ⇒ CoverTwistHolonomy 环戾 (悖)    │
 │         │                                                                                   │
 │         └──► ③ ScopedCharts 局部子模态 (push 拉回隔离 / rollback 精确退 / lossyFaceSeal 商推) │
 │                   └── 障碍 I: 非T₀商投影 τ_π 同纤维分裂 ⇒ FiberSplit / PrefixSplit (验 ⊭)   │
 │                                                                                             │
 │  ⑥ 跨主体 1D 同步: Synced ⇔ 联合商重置 ResetsOn (满射永不同步; 表面同步仍容 Response.conflict)  │
 └──────────────────────────────────────────────┬──────────────────────────────────────────────┘
                                                │
           ⑦ 站点与观察拓扑的自身演化 (严格区分机算核验 vs 外部发现边界)
           ├── 解字: 沿溯源记录展开有损封口, 恢复已有更细 τ_(token,slice)
           ├── 开维: 外部给出 probe ──► 仅在碰撞类上生长 Σ-纤维加细 τ_O ──► CoverStageExpansion 3票重验
           ├── 凝结: 跨独立情境重复交集通过 EarnsCoalescence (+c_drift) 压成极小因果商算子
           └── 退  : 纯理保留, 失效 ApplicationRecord/覆盖在只增纪年退场, 触发 Post-Cut Impact Notice
```

### 8.2 七维对照与认识论台账（`[已证]` vs `[精确数学模型]` vs `[不可自动化的外部边界]`）

| 面向 | 统一图景中的数学实体 | `[已证]`（`formal/Dao/Core/` 零公理 `Init` 支撑） | `[精确数学模型]`（规范结构，非装饰术语） | `[不可自动化的外部边界]` |
|---|---|---|---|---|
| **1. 空间与开集** | 观察拓扑 $\tau_\pi$ + 特化预序 `ContextDominates` + Alexandrov 开集格 $\Omega(\mathcal{P})$ | `Closed`、`readsOffIffFibers`、`wideningRefinesSeparates`（`Observation`）；`HeytingFive`、`coproductNotDefinableFromNegAndProd`、`PrecondFiber.refines`（`CoproductAndCovering`） | $\Sigma = W \times \text{ScopedState}(\text{Epi}, F)$ 双层状态空间上的聚焦/收缩语义 | 哪些物理与社会变量被选入初始投影 $\pi$（现实建模边界，受 `DE-32` 失忆税约束） |
| **2. 单步算子** | 键控部分转移 $\mathcal{T}(\mathcal{C}_{\text{cover}}, w_t, \text{Prior}_0, \text{Alt}(w_t))$ | `bareStreamExactIffKeyIndep`、`ablationNotBareRepresentable`（`SerialStream`）；`WallTaint.join`、`resolveFocus`（`CoproductAndCovering`） | `.wen1` + `WIR-1` 全量词元交代与槽位级 `Alt`（`closed/open/derived`），输出四值带见证裁决 | 开放自然文本中缺失 $\mathcal{C}_{\text{cover}} / \text{Prior}_0 / \text{Alt}$ 的自动消歧（[`08-slice2`](08-slice2-admission-test.zh.md) `0/24 STOP`） |
| **3. `CoverSite` vs `ScopedCharts`** | 站点层粘合 vs 认识栈局部拉回与商前推 | `crossingSpansNotProperlyNested`、`constantMapMergesPositions`、`outerFramesPreserved`、`pushPopRollbackExact`、`lossySealCreatesFiberSplit`（`SerialStream`）；`globalGlueIffCompatCocone`（`CoproductAndCovering`） | `WIR-1` 禁止 `CoverSite` 跨越未闭合 `scope push`、`FramedWeb` P1–P3 + `lueGuardShiftReopensQue`（`SituationOperator`/`MacroUnit`） | 流式无标点字流的在线重断句与多候选调度算法（[`SYNTHESIS §3.5`](../../../history/design-archive/nature-of-wen/SYNTHESIS.zh.md#L97) 仍开放） |
| **4. `FiberSplit` vs 环戾** | 非 $T_0$ 商不可分 vs 闭环单值化无不动点 vs 类型错 | `FiberSplit`（`Observation`）、`PrefixSplit` / `splitPassesBad` / `exactRange`（`FiniteLog`）、`extractorBlindspotWall`（`Boundaries`）；`CoverTwistHolonomy` / `coverTwistHolonomyRefutesGlue` / `mobiusPairwiseOverlapConsistent`（`CoproductAndCovering`/`ScaleUnit`） | 严格三分：商纤维分裂（`缺`）、同值域闭环无不动点（`悖`）、谓词类型跃迁偷换如 `B2`（核判型 `Rejected`） | 有限样本中尚未碰到分裂对时的无先知不可知性（零命中仅可记 `未`） |
| **5. 不可逆 `Cut`** | $W$ 层可达锥 $\text{Cone}^+(w)$ 坍缩 vs $E$ 层可撤销性 | `absorbingCutBlocksReturn`、`irrevCutEscapesRollback`（`SerialStream`）；`CutAt.turnInTimeIff`、`NoReturnAt`、`monitorPlantEarlySavesVsBlindCollapse`（`Persistence`） | `WIR-1` `WorldToken` 仿射消费 + `scope` 内禁 `cut` + 运行时四态协议与 Post-Cut Impact Notice | 外部副作用的真实物理不可逆性（`Indeterminate` 超时状态不能靠重试消除） |
| **6. 跨主体同步** | 共享 1D 流诱导联合商重置 `ResetsOn` vs `Response.conflict` | `syncedIffJointReset`、`resetWithSurjBridgeSynced`、`surjectiveStreamNeverSyncs`、`involutionNeverSyncs`、`surfaceSyncAllowsDecisionConflict`、`preCutProbeRestoresShared`（`SerialStream`）；`Response.sharedIffCommon`（`Observation`） | 协同前 `Prior₀` 集合求差握手 + `t < t_dead` 时在已登记候选轴上派发正交探针 `验路` | 未在双方词表/规则中登记的隐轴发现与价值立向取舍（`独 ⊭`、`ParamIndep.notEntails`、`DE-24` `SLICE3-BLIND-V1 DEFEATED`） |
| **7. 自反演化** | 站点与观察拓扑的 `解字 / 开维 / 凝结 / 退` 四算子 | `decompressionRestoresLostDistinction`、`allOldSlicesFailOnNovelSplit`、`cachedInattentionSplit`、`cachedCompressionOpensDimension`（`AttentionAndCompression`）；`openByProbe`（`Openness`）；`CoverStageExpansion`（`CoproductAndCovering`）；`EarnsCoalescence`、`minimalCausalQuotientUniversal`（`CausalCompression`） | `ApplicationRecord (UseId)` 强制显式化载体 `BridgePosit` + 非二值 `ReceiptLedger` + 悬而未凝上限 `3` + DAG 去重 `c_drift` + 只增纪年 `退` | **探针创生问题**（`probe : S → Bool` 必须由外部实验撞出或人工提出，不可在旧切片内无中生有）；自然语真实 `c_drift` 度量；以及最终保留或退场哪个目标的规范选择（`独 ⊭`） |

---

### 8.3 必须死守的三条硬边界（为什么这套图景不会滑回「过家家」）

1. **模世之界（`验 ⊭`）：** `exactRange` 与 `extractorBlindspotWall`（[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L143)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L121) `[已证]`）共同表明：只要 $\pi$ 是有限表面投影，就无法封死投影之后的异值分岔。[`09-slice3-blind-guardrail-test.zh.md`](../../../history/design-archive/nature-of-wen/09-slice3-blind-guardrail-test.zh.md) 在盲测集 `SLICE3-BLIND-V1` 上亲手证明：即使拿 0 公理结构探针 `Arm4_StructuralProbe`（`BenFPR = 0.2667`、`p = 0.179565` `DEFEATED`）试图自动改判 `GROUNDED`，也不仅双双未过 `G2/G3`，还打开了把 `MultiSeasonRegen.lean` 封闭海湾定理误放为真实雪蟹坍塌安全证书的 `S3-ADV-04` 漏报洞。因此**任何世界应用必须强制经由显式 `ApplicationRecord (UseId)` 与外部 `ReceiptLedger` 接受驳斥，永不可由核内纯 `理` 或静态探针替代**。
2. **律义之界（`独 ⊭`）：** `ParamIndep.notEntails`（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L163) `[已证]`）与 `physicalCompatOrthogonalToNormative`（[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) `[已证]`）划清：无论站点拓扑、同步重置、还是因果凝结做得多精确，纯动力学之「道」永远推不出该选哪个价值目标之「道」（`愿` 必须由人承担并显式留痕）。
3. **探针发现不可自举之界：** `cachedInattentionSplit` 明确将区分性探针 `probe : S → Bool` 置于前提假说位置；`08-slice2`（`0/24` `定`）与 `EBS-SNOW-CRAB-V1`（`11.304×`）共同确认：真正改变认知拓扑的新开集，**只能通过撞上外部现实（`验`）并付出代价后被人类或跨主体实验带回**，任何关起门来的 `文 → 文 → 文` 迭代都不会长出新维度。
