# 观测、行动与纤维的生成核：结构、变换、对应规律与信息演化

> **定位与来历（2026-12-11）**
> 本文由 Gemini 4 Neon 与 Codex Astra 交叉推演并核对 `formal/Dao` 源码后整理而成。
>
> **收录说明**　这是 12 月 11 日研究观测、信念与行动的核稿。保留当时的论证与工程建议，省去本机会话信息，源码链接已改为仓库相对路径。这里从已经给定的读数和动作出发。它们如何形成，见[当前研究入口](README.md)。
>
> **地位标记**（贯穿全文）：
> - `〔已证〕`：已在仓库 Lean 4 源码中形式化并核对到具体文件与行号；
> - `〔可证推论〕`：数学推导完整、零隐藏前提或给出显式反模型，但不声称仓库已有同名 Lean 定理；
> - `〔已证不可能〕`：在明确前提下的不可能性定理；
> - `〔论证〕`：架构判断或概念收紧；
> - `〔开放〕`：尚待建立机制或经验辨认的研究问题。
>
> 在零公理（`Init`-only）Lean 语境下，下文所有集合等式均读作谓词上的**逐点双向蕴含（`∀ s, P s ↔ Q s`）**。

---

## 一页总览：这个核到底是什么

`〔论证〕` 把共识收紧为一句话：**世界按转移关系变化，读者按观测历史排除不相容的运行，控制者只能依据自己能区分的信息选择下一步。**

这个生成核不是《文》检查器里的 15 个静态语法构造（那是 `KERNEL-0` 的验证底座），而是一个**带纤维的观测–行动闭环**：

```mermaid
flowchart LR
  W["底层世界变化 (S, R_a)"] -->|"窗投影 q : S → O"| F["观测纤维 F_o = q⁻¹(o)"]
  F -->|"结合历史 / 前向滤波"| B["历史信念 B_h ⊆ F_o"]
  B -->|"围绕可区分信息选动作 π"| A["行动 / 主动探测 a"]
  A -->|"施加于世界并触发新转移"| W
  B -->|"信念内目标分裂 / 要求相反决策"| S["纤维分裂见证 FiberSplit"]
  S -->|"在截止前新增区分 p"| R["窗细化 q' = (q, p)（展）"]
  R -->|"更细的纤维"| F
  B -->|"在变与辨下闭合不裂"| Z["不变式身 / 获胜信念（成）"]
```

核心中有两个必须分开的数学对象：
1. **观测纤维（Observation Fiber）** $F_o = q^{-1}(o)$：给定一扇窗，当下与读数 $o$ 相容的全部底层状态。
2. **历史信念（History Belief）** $B_h$：给定一段实际经历的动作–读数记录 $h$，与整段记录相容的所有运行的终点集合。

**闭环最有数学内容的地方，正是 $B_h$ 与 $F_{o_t}$ 可以严格不同**——而且这个差别会直接改变哪些动作可以安全执行、何时必须保留记忆、何时可以通过主动探测分裂纤维、以及何时必须打开一扇更细的新窗。

> [!IMPORTANT]
> **主干设计主句〔论证〕：** 固定一扇窗，核给出它能读什么、能守什么；固定可用动作，历史滤波给出主体此刻还须面对哪些可能，信念安全核给出它还能统一地做什么；发现这些可能要求相反决定时，延展就有了一个精确目标——**在不可逆决定仍来得及之前，取得足以分开它们的观测。**

---

## 一、最小生成核的精确数学结构

### 1.1 按问题逐层叠加的最小数据

`〔论证〕` 核没有必要一开始塞满字段，应当按「要回答什么问题」逐层加上最小数据：

| 层次 | 地位 | 要回答的问题 | 最小数学数据 |
|---|---|---|---|
| **L0 · 变与辨** | `〔论证〕` | 世界怎么走、读者分得清什么 | 载体 $S$、一步转移 $R \subseteq S^2$、观测等价关系 $E \subseteq S^2$（若需具名读数，给窗 $q : S \to O$，令 $s E t \iff q(s)=q(t)$）。 |
| **L1 · 守与起点** | `〔论证〕` | 什么算守住、从哪里起步 | 守卫 $G \subseteq S$；谈单个活单元时给种点 $s_0 \in S$，谈未知初态时给先验可能集 $I \subseteq S$。 |
| **L2 · 围绕观测行动** | `〔论证〕` | 主体围绕当前读数选动作 | 动作集 $A$ 与各动作转移 $R_a \subseteq S^2$；无记忆策略 $\pi : O \to A$，诱导闭环关系 $s R^\pi t \iff s R_{\pi(q(s))} t$。动作由主体选，选定动作后的分支由环境决定；取 $A=\{*\}$ 退回被动系统。 |
| **L3 · 记忆与历史** | `〔论证〕` | 主体记住过去 | 策略读取动作–读数历史 $h = o_0 a_0 o_1 \dots o_t$；有限记忆实现由 $(M, m_0, \alpha, \eta)$ 给出（$m' = \eta(m, a, o')$）。取完整历史得完美回忆，取相容终点集得**信念记忆**。 |
| **L4 · 换窗与开维** | `〔论证〕` | 主体改变以后能观察什么 | 候选窗族 $\{q_m\}$ 及选窗/装窗规则（若探测有扰动或耗时间，将传感器模式并入状态 $S$）；若连状态载体也扩充，则需从新阶段回投影到旧阶段的映射与旧断言保真条件。 |

`〔可证推论〕` 有限性不必写进核的公理。`Process` 允许无限状态、无限读数、死端与自环；即使 $O$ 只有两个值，任意长历史也可区分无限多初态；反之，即使系统每步都动，也可只有单一读数。因此 **「会动」「存在差异」「这扇窗读得出差异」** 是三个彼此独立、须分别检验的前提（[Unfolding.lean](../../../formal/Dao/Core/Unfolding.lean#L24-L38)）。

### 1.2 源码里已经有什么，真正缺什么

跨模型核对 `formal/Dao` 源码后，发现仓库其实已经跨过了两道容易被低估的门槛——许多关于观测闭环和历史信念的一般定理**已经在 `Dao.Analysis.Synthesis` 里**，真正缺的是把它们与零公理 `Dao.Core` 里的 `ReachLift` / `RecallLift` / `JointKernel` 精确接通：

| 地位 | 模块与源码锚点 | 已承担的内容 |
|---|---|---|
| `〔已证〕` | [Unfolding.lean](../../../formal/Dao/Core/Unfolding.lean#L24-L76)、[Observation.lean](../../../formal/Dao/Core/Observation.lean#L321-L355) | 过程、有限迹、可达与运行；`Box`、`Closed`、`FiberSplit`、`fiberDecode`、`readsOffIffFibers`、`exactSummaryIffFibers`。 |
| `〔已证〕` | [Persistence.lean](../../../formal/Dao/Core/Persistence.lean#L35-L120)、[JointKernel.lean](../../../formal/Dao/Core/JointKernel.lean#L44-L176)、[Unit.lean](../../../formal/Dao/Core/Unit.lean#L41-L91) | 零公理 `Gfp`、`Lfp`、`BestSound`、`ViabilityKernel`、`KnowsAlways`、`JointKernel`、`fourLevels`；`Triple`、`body`、`ZiCore`、`AsWhole`。 |
| `〔已证〕` | [IntersubjectiveField.lean](../../../formal/Dao/Core/IntersubjectiveField.lean#L322-L335)、[ImpermanentBecoming.lean](../../../formal/Dao/Core/ImpermanentBecoming.lean#L408-L450)、[LandedCatch.lean](../../../formal/Dao/Core/LandedCatch.lean#L281-L295) | 读数驱动的确定性闭环（`FieldImageAction`、`guidedIter`）；切片受限策略一步障碍（`pureChaosDestroysSlicePolicy`）；渔场精确历史期限（`catchHistoryDeadline`）。 |
| `〔已证〕` | [Synthesis.lean](../../../formal/Dao/Analysis/Synthesis.lean#L1927-L2210)（Rank 1，含经典公理） | 一般非确定系统的前向滤波 `beliefNext` / `beliefAlong`、相容运行语义 `memBeliefAlongIffObsRun`、信念安全算子 `guardOp`、`WinningBelief`、`winningBeliefIffSafePolicy`、闭环核桥 `winningBeliefClosedLoopKernel` 及有限稳定界与合成 `finiteExecSynthesis`。 |
| `〔已证〕` | [CausalCompression.lean](../../../formal/Dao/Core/CausalCompression.lean#L113-L260)、[Openness.lean](../../../formal/Dao/Core/Openness.lean#L801-L875)、[FiniteLog.lean](../../../formal/Dao/Core/FiniteLog.lean#L106-L150) | 因果与手术最大互模拟 `CausalEquiv` 及最粗商泛性质；裂口到扩展 `endogenousGenesisOfAgreeWitness` 与动作词探针 `endogenousHistoryGenesis`；容许轨迹类上的精确前缀边界 `FiniteLog.exactRange`。 |
| `〔已证〕` | [MacroUnit.lean](../../../formal/Dao/Core/MacroUnit.lean#L217-L370)、[MarginTransfer.lean](../../../formal/Dao/Core/MarginTransfer.lean#L126-L170)、[LivingUnit.lean](../../../formal/Dao/Core/LivingUnit.lean#L246-L260)、[LosableUnit.lean](../../../formal/Dao/Core/LosableUnit.lean#L221-L325) | 修复后的宏观身 `webMacroBody`；余量转移越线 `offsetUsedBreaches`；身内每步改读数永动的 `stationRunsForever`；有盲区且非 `AsWhole` 的五态水池子 `LosableUnit`。 |
| `〔开放〕` | **Core 尚未补齐的接缝** | 在 `Init`-only 零公理 Core 里，把**任意带标签过程的历史滤波、满纤维保持判据、信念安全博弈证书与显式动作选择器**接到同一接口上；以及一般历史观测器的 Myhill–Nerode 最小化。 |

---

## 二、三层「不动」与流动焦点（Universal Invariance vs Focus）

`〔论证〕` 为了把「绝对不动的规律」与「看似不动、实则一直在变的焦点」讲得滴水不漏，必须把「不动」拆成**三个不同类型层面**：

1. **状态不动点（State Fixed Point）**：$s = f(s)$。
   - 这不是活着的系统。一个活着的「子」（`ZiCore`）完全不需要状态静止，甚至不需要读数静止：在 [LivingUnit.lean](../../../formal/Dao/Core/LivingUnit.lean#L246) 的 `stationRunsForever` 中，从身内任意点出发，**每走一步状态和读数都在变**，但每一步都留在身内。
2. **性质/算子不动集（Invariant Set / Operator Fixed Point）**：$\Phi(W) = W$。
   - 例如 `身 = JointKernel`、存续核 `ViabilityKernel`、因果等价 `CausalEquiv`、获胜信念族 $\mathcal{W}_G$。对一个给定的系统与窗，这个**集合/关系本身是不动的**，而具体的状态 $s_t \in \text{身}$ 或当前信念 $B_t \in \mathcal{W}_G$ 是**在不变式内部不断流动的焦点**。
   - `〔已证〕` 因此，「身不裂」的精确含义不是「焦点停在当前同一根纤维内」，而是：**「焦点始终留在身内，且身对它所包含的每一条观测纤维都是饱和的」**（允许穿过许多纤维，也允许在同一纤维内流动）。
   - 一旦换了过程或换了窗，$\Phi$ 变了，这个不动集本身也会变。
3. **跨实例结构母律（Universal Structural Invariance）**：
   - 例如「对*任意*单调算子 $\Phi$，$\nu \Phi$ 都满足展开律 `gfpFixed`」、「对*任意* $(S, q)$，都有 $q_! \dashv q^* \dashv q_*$ 与 `readsOffIffFibers`」、「对*任意* $(P, q)$，都有滤波–安全伴随 $U_{a,o}(B) \subseteq X \iff B \subseteq [R_a] (F_o \Rightarrow X)$」。
   - **这才是严格意义上的 Universal Invariance**：它不依赖具体状态、具体窗、甚至具体系统实例；更换整个世界模型，它仍然绝对不动。

---

## 三、核内部的变换、构造与生成边界

### 3.1 单个固定单元内必然生成的对象

`〔可证推论〕` 对任意二元关系 $D \subseteq S^2$，记 $D^*$ 为其自反传递闭包，$[D]X = \{s \mid \forall t,\, s D t \Rightarrow t \in X\}$，$\langle D \rangle X = \{s \mid \exists t,\, s D t \land t \in X\}$。核心算子有三种等价读法（[Persistence.lean](../../../formal/Dao/Core/Persistence.lean#L141)、[JointKernel.lean](../../../formal/Dao/Core/JointKernel.lean#L599)）：

$$\mathcal{I}_D(G) \;=\; [D^*]G \;=\; \nu X.\,\bigl(G \cap [D]X\bigr) \;=\; \text{包含于 } G \text{ 内的最大 } D\text{-闭集}$$

它是一个单调、幂等、向内收缩的内核算子；与之对偶的前向闭包 $B \mapsto \mathrm{Post}_{D^*}(B)$ 是包含 $B$ 的最小 $D$-闭集。

`〔已证〕` 取 $D$ 分别为一步转移 $R$、同读等价 $E$、二者的并 $R \cup E$，记 $V(G)=\mathrm{ViabilityKernel}(P,G)$、$K(X)=[E]X$、$J(G)=\mathrm{JointKernel}(P,q,G)$，则 [JointKernel.lean](../../../formal/Dao/Core/JointKernel.lean#L176) 的 `fourLevels` 与 `sixSeparates` 证明了严格四层嵌套：

$$J(G) \;\subseteq\; V\bigl(K(V(G))\bigr) \;\subseteq\; K(V(G)) \;\subseteq\; V(G)$$

- $V(G)$：实际会一直守住（存续）；
- $K(V(G))$：`KnowsAlways`，只看窗的人**此刻知道**它会一直守住（最好的一次性可读证书）；
- $V(K(V(G)))$：沿真实未来**一直保有**这份知晓；
- $J(G)$：允许任意交错「走一步」与「在纤维内跳」后仍守住（最大的可读不变量）。

结合 `KERNEL-0-PLAN` C9 定下的两套独立二分——**量词（`凡` $[R]$ / `有` $\langle R \rangle$）** $\times$ **极值（`大极` $\nu$ / `小极` $\mu$）**，必然生成四格基本构造：

| 地位 | 构造 | 直观名（阴/阳两爻） | 精确语义与构造性注意 |
|---|---|---|---|
| `〔已证〕` | $\nu X.\,(G \land [R]X)$ | 凡·大极（两阴：一直守住） | 所有有限可达态都在 $G$；死端只要在 $G$ 内也可进入，故 `Triple.body` 另加 `CanStep` 排除空真。 |
| `〔可证推论〕` | $\mu X.\,(H \lor \langle R \rangle X)$ | 有·小极（两阳：到得了） | 存在到达 $H$ 的有限路径（长可为 0）。 |
| `〔可证推论〕` | $\nu X.\,(G \land \langle R \rangle X)$ | 有·大极（一阳一阴：还能一直走） | 存在含起点的 $G$ 内区域，每点都有留在区域内的后继。在零公理环境里，要从逐点 `∃` 抽出一条数据级的无限运行，另需显式后继选择器。 |
| `〔可证推论〕` | $\mu X.\,(H \lor [R]X)$ | 凡·小极（一阴一阳：必定走到） | 由 $H$ 及「所有后继已纳入」的点归纳生成；要排除死端须加总性或 `CanStep`；在无限分支树上不自动给统一有限步数界。 |

`〔已证〕` [Persistence.lean](../../../formal/Dao/Core/Persistence.lean#L94) 的 `lfpForceNotGfpAvoid` 证明了「被迫达到」与「可永远避开」互不相容；在无排中律的零公理环境里，把排斥加强成严格补集等式需额外可判定/稳定性条件。

### 3.2 商过程、「成与展」、窗格与多单元粘合

- **商过程与无条件拉回 `〔已证〕`**：`observedProcess` 在读数上放边 $o \xrightarrow{a} o'$ 当且仅当*存在*代表 $s \in F_o, t \in F_{o'}$ 使 $s R_a t$。虽然拼接商边时可换中间代表，对任何读数守卫 $g$ 仍无条件成立（[JointKernel.lean](../../../formal/Dao/Core/JointKernel.lean#L223)）：
  $$J(q^* g) \;=\; q^*\!\left(V_{\mathrm{observedProcess}}(g)\right)$$
  若要求商路径从**指定的真实起点**逐步展开，则精确充要条件是 `FiberLift`（[MacroUnit.lean](../../../formal/Dao/Core/MacroUnit.lean#L68)、[Unfolding.lean](../../../formal/Dao/Core/Unfolding.lean#L258)）。
- **「成」与「展」的信息代价 `〔可证推论〕`**：对动作词 $w$ 定义宏边 $s R_w t \iff \mathrm{Trace}(P, s, w, t)$，满足 $R_\epsilon = \mathrm{Id}$ 与 $R_{uv} = R_u \cdot R_v$。这是**存在性折叠**：如果 $s \to u \to t$ 与 $s \to v \to t$ 共享首尾与动作词，宏边无法区分走过哪条中间路，端点安全也不自动保证中途守线。要让「展」无损还原原片段，编码须对所需片段信息单射，或宏对象须携带显式见证（尤其注意 `Trace` 在 Lean 中取值于 `Prop`）。
- **窗的格结构（细分与粗化）`〔可证推论〕`**：在同一载体 $S$ 上按等价关系包含排序（越小越细）：
  - **共同细化（加一扇窗）**：配对窗 $(q_1, q_2)$，等价关系为 $E_1 \cap E_2$（[AttentionAndCompression.lean](../../../formal/Dao/Core/AttentionAndCompression.lean#L110)、[CompoundDynamics.lean](../../../formal/Dao/Core/CompoundDynamics.lean#L89)）；
  - **最细共同粗化**：等价关系为 $(E_1 \cup E_2)^*$（必须取传递闭包，两等价关系的并一般不传递）。
- **多单元合成与粘合 `〔已证〕`**：同步积沿共享字母表执行（`traceProductIff`）；局部截面拼成全局截面需局部性与覆盖重叠相容（`HorizonAtlas.globalIffPairwiseAgree`）；合成宏观活身 `webMacroBody` 还需精确宏窗、池化预算与局部步可粘合（[MacroUnit.lean](../../../formal/Dao/Core/MacroUnit.lean#L217-L362)）。

### 3.3 生成边界：什么生成不出来？

1. **资源耗尽律不是「变 + 辨」白给的 `〔可证推论〕`**：同一张两点循环图，既可配恒定库存，也可配交替增减库存；非平凡耗散律必须额外给出资源量与转移的耦合等式（如 [MarginTransfer.lean](../../../formal/Dao/Core/MarginTransfer.lean#L126) 的 `PaidFromMargin`）。
2. **两条已证不可推边界 `〔已证不可能〕`**：
   - `独 ⊭`：独立于规范参数的动力学律推不出规范目标（[Boundaries.lean](../../../formal/Dao/Core/Boundaries.lean#L174)）；
   - `验 ⊭`：容许轨迹类若存在前缀分裂，有限前缀签不出精确永恒证书（[FiniteLog.lean](../../../formal/Dao/Core/FiniteLog.lean#L106)）。
3. **获得新探针的物理/计算机制 `〔开放〕`**：数学上从分裂见证可写出分离两点的函数，但主体是否拥有该实验手段、能否在截止前完成、测量是否会摧毁守卫，都不由核白给。

---

## 四、转化规律、单射、双射与伽罗瓦连接

### 4.1 严格成立的单射、双射与伴随

#### (1) 窗上的三重伴随 $q_! \dashv q^* \dashv q_*$ `〔可证推论〕`

对窗 $q : S \to O$，在按包含排序的谓词格上定义三个算子：

$$\begin{aligned}
q_! X(o) &\iff \exists s,\; q(s)=o \land X(s) && \text{（存在前推 / 可能像，即库中 } \texttt{fiberDecode}\text{）} \\
q^* Y(s) &\iff Y(q(s)) && \text{（拉回）} \\
q_* X(o) &\iff \forall s,\; q(s)=o \Rightarrow X(s) && \text{（全称前推 / 必然核心）}
\end{aligned}$$

它们构成严格的三重伴随：

$$q_! X \subseteq Y \;\Longleftrightarrow\; X \subseteq q^* Y, \qquad q^* Y \subseteq X \;\Longleftrightarrow\; Y \subseteq q_* X$$

由此直接生出两个幂等纤维算子，夹住任意性质 $X$：
- **最小饱和外包（碰到 $X$ 的整条纤维）**：$C_E X = q^* q_! X$；
- **最大饱和内核（完全落在 $X$ 里的纤维）**：$K_E X = q^* q_* X$；
- 恒有 $K_E X \subseteq X \subseteq C_E X$，且 $X$ 经窗可读 $\iff K_E X = X \iff C_E X = X$（[Observation.lean](../../../formal/Dao/Core/Observation.lean#L321-L338)）。

#### (2) 实像读数性质与纤维饱和性质的严格双射 `〔可证推论 / 已证〕`

记实际可达读数集 $O_{\mathrm{real}} = q(S)$，记 $\operatorname{Sat}(E)$ 为对 $E = \ker q$ 封闭的谓词类，则拉回 $q^*$ 与存在前推 $q_!$ 给出严格双射：

$$\mathcal{P}(O_{\mathrm{real}}) \;\cong\; \operatorname{Sat}(E)$$

- 若把左边扩大到全部 $O$，则 $q^* : \mathcal{P}(O) \to \mathcal{P}(S)$ **单射当且仅当 $q$ 满射**（反例：$S=\{s\}, O=\{0,1\}, q(s)=0$ 时，$\varnothing$ 与 $\{1\}$ 拉回相同；在空纤维上 $q_! X$ 恒假而 $q_* X$ 恒真）。
- 在状态层，一般成立的是余像到实像的双射 $S / E \cong q(S)$（群作用版本已证于 [GroupFactorization.lean](../../../formal/Dao/Core/GroupFactorization.lean#L255) `equivHomFactorizesGuiQiShu`）。

#### (3) 前向推进与后向模态的伴随（统一滤波与安全性）`〔可证推论〕`

对任意转移关系 $D \subseteq S^2$，前向像 $\mathrm{Post}_D$ 是后向框 $[D]$ 的左伴随：

$$\mathrm{Post}_D(B) \subseteq X \;\Longleftrightarrow\; B \subseteq [D]X$$

把它特化到一步动作 $R_a$ 与新读数纤维 $F_o = q^{-1}(o)$ 上，立刻得到**前向滤波更新 $U_{a,o}(B) = \mathrm{Post}_a(B) \cap F_o$ 与后向带条件安全性的精确伴随**：

$$U_{a,o}(B) \subseteq X \;\Longleftrightarrow\; B \subseteq [R_a] (F_o \Rightarrow X)$$

这说明**前向纤维信息演化**和**后向安全核推导**并不是两套数学，而是同一对伴随的两端。

#### (4) 编码–截面诱导的幂等规范化双射 `〔可证推论 / 已证〕`

若编码 $e : S \to C$ 配有显式截面 $r : C \to S$ 满足 $e(r(c)) = c$（如 [CausalCompression.lean](../../../formal/Dao/Core/CausalCompression.lean#L195) 的 `CompressionPoint.sectionBack`），则 $r$ 单射、$e$ 满射，规范化算子 $N = r \circ e$ 幂等（$N^2 = N$），并给出严格双射：

$$C \;\cong\; \operatorname{Fix}(N) \;=\; \operatorname{im}(r)$$

注意：不动性属于「选代表的规范化」，不表示代表在世界动力学下静止；且只有 $r \circ e = \mathrm{id}_S$ 时才是全部微观状态与码的双射。

#### (5) 窗的划分格与性质族之间的反序伽罗瓦连接 `〔可证推论〕`

对任意性质族 $\mathcal{A} \subseteq \mathcal{P}(S)$，定义其不可区分关系 $\operatorname{Ind}(\mathcal{A}) = \{(s,t) \mid \forall P \in \mathcal{A},\, P(s) \leftrightarrow P(t)\}$，则有反序伽罗瓦连接：

$$\mathcal{A} \subseteq \operatorname{Sat}(E) \;\Longleftrightarrow\; E \subseteq \operatorname{Ind}(\mathcal{A})$$

- **完整可读族精确恢复窗**：$\operatorname{Ind}(\operatorname{Sat}(E)) = E$（因为每一点自身的 $E$-等价类就是一个可读性质）；
- **部分指标只恢复更粗划分**：$\mathcal{A} \subseteq \operatorname{Sat}(\operatorname{Ind}(\mathcal{A}))$；
- **联合核的单调性但非单射**：$E_{\mathrm{fine}} \subseteq E_{\mathrm{coarse}} \implies J_{\mathrm{coarse}}(G) \subseteq J_{\mathrm{fine}}(G)$，但即使给定所有 $G$ 的 $J(G)$ 也未必能反推窗（反例：强连通有限图上，$G=S$ 时核为 $S$，任何真子集核都为空，换任何窗结果全同）。

#### (6) 历史商、任务最小自动机与最粗因果商 `〔可证推论 / 已证〕`

- 非空相容历史到信念的映射 $h \mapsto B_h$ 满射到**可达信念集**，按「信念相同」取商得双射；
- 对指定任务语言 $L$，Myhill–Nerode 右同余 $h \equiv_L k \iff \forall w,\, hw \in L \leftrightarrow kw \in L$ 的商才是任务最小确定识别器（信念自动机只有当每对不同可达信念都能被某任务续词分开时才已最小）；
- 对固定读出、被动更新与容许确定性干预，`CausalEquiv` 是最大互模拟，[CausalCompression.lean](../../../formal/Dao/Core/CausalCompression.lean#L249) `minimalCausalQuotientUniversal` 证明了到其最粗商 `qMin` 的唯一因子分解。

### 4.2 六处「看似双射实则不是」的陷阱与反例

| 常见误觉 | 地位 | 真实情况与精确反例 / 充要条件 |
|---|---|---|
| 状态空间 $S \cong$ 观测空间 $O$ | `〔可证推论〕` | 仅当 $q$ 双射；一般仅有 $S/E \cong q(S)$。 |
| 一切不动集 $\cong$ 有限《文》字 | `〔已证不可能〕` | 取 $S=\mathbb{N}$ 且每态自环，每个子集都是不变集，对角线论证 [Openness.lean](../../../formal/Dao/Core/Openness.lean#L86) `claimsIncomplete` 证明无满射。 |
| 历史信念知识 $\equiv$ 无记忆 `KnowsAlways` | `〔可证推论〕` | 对所有当前性质同判 $\iff B_h = F_{o_t}$；若 $B_h \subsetneq F_{o_t}$，取性质 $H = B_h$ 即分离。 |
| `FiberLift` $\iff$ 满纤维一步保持 | `〔可证推论〕` | **方向恰好相反！** 见 §5.2 两态反例 $f(0)=f(1)=0$。 |
| 相同有限迹语言 $\iff$ 互模拟 | `〔可证推论〕` | 非确定系统上迹等价严格弱于互模拟（先分支后选 $b/c$ vs 一步后兼有 $b,c$）；确定性 Moore 机对全部输入词比较输出时才重合。 |
| 商过程可永续走 $\implies$ 原过程活身非空 | `〔已证不可能〕` | [JointKernel.lean](../../../formal/Dao/Core/JointKernel.lean#L367-L373) `loopOrDead`：自环点与死点同读，商过程永动而原活联合核为空（`observedLiveNotJointLive`）。 |

---

## 五、纤维信息的演化与系统推导

### 5.1 前向滤波方程与三种截然不同的信息变化

`〔可证推论 / 已证〕` 给定先验 $I \subseteq S$ 与记录 $h$，记 $\mathcal{H}(h)$ 为与 $h$ 相容的全部具体有限运行，则历史信念是它们的终点投影：

$$B_h = \{\operatorname{last}(\rho) \mid \rho \in \mathcal{H}(h)\}, \qquad B_{o_0} = I \cap F_{o_0}$$

延长一步（执行动作 $a$，观测到新读数 $o$），得到**精确的前向滤波演化方程**（已在 [Synthesis.lean](../../../formal/Dao/Analysis/Synthesis.lean#L1927-L2035) 以 `beliefNext`、`beliefAlongSnoc`、`memBeliefAlongIffObsRun` 形式化）：

$$B_{hao} \;=\; U_{a,o}(B_h) \;=\; \mathrm{Post}_a(B_h) \cap F_o, \qquad \mathrm{Post}_a(B) = \{t \mid \exists s \in B,\, s R_a t\}$$

> [!NOTE]
> **协议对齐细节〔已证〕：** `Synthesis.lean` 中令 `beliefAlong … [] = B₀`、首动作取 `π []` 之后读数才依次入表。若采用「开局先看 $o_0$ 再出第一步」的协议，应先据 $o_0$ 截出 $B_0 = I \cap F_{o_0}$ 并将 $o_0$ 纳入初始记录。

推导信息演化时，必须把**三种经常混淆的现象**拆开，它们由完全不同的集合关系见证：

1. **新观测收缩预测（当步获知）**：设本步预测 $D = \mathrm{Post}_a(B)$。对可能读数 $o$，恒有 $D \cap F_o \subseteq D$；严格排除候选 $\iff \exists t \in D,\, q(t) \neq o$；不同 $o$ 的后验两两不交，其并等于 $D$；空后验意味着该记录在模型与先验下不可能。
2. **跨时刻扩散 vs 汇合（不存在 $B_{t+1} \subseteq B_t$）**：
   - **环境引入新不确定性（分叉扩散）**：一个已知单态沿同一动作分叉到十个同读后继，完美记忆者此刻也有十个候选；
   - **系统抹去过去差异（汇合）**：一百个旧状态汇入同一个后继，此刻状态完全已知，但**原来的初态**仍未知。要问「关于过去学到了什么」，必须看旧候选回推集：
     $$D^{\mathrm{old}}_{a,o}(B) \;=\; \{s \in B \mid \exists t,\; s R_a t \land q(t) = o\}$$
3. **读者丢弃历史（记忆遗忘）**：把历史信念 $B_h$ 退化成当前整条观测纤维 $F_{o_t}$。它何时完全不丢当前状态信息，由下面的四条交换判据精确回答。

### 5.2 四条交换判据一张表看透（核心代数推导）

记 $T = R^* = \mathrm{Reach}(P)$，关系复合 $D \cdot H$ 表示先走 $D$ 再走 $H$，纤维饱和 $C = \mathrm{Post}_E$，可达前推 $L = \mathrm{Post}_T$：

| 判据名称 | 地位 | 关系包含式 | 集合算子式 | 精确语义 |
|---|---|---|---|---|
| **`ReachLift`**（无盲） | `〔已证 / 可证推论〕` | $E \cdot T \subseteq T \cdot E$ | $\forall B,\; L(CB) \subseteq C(LB)$ | 换同读起点能走到的**读数**，原起点也能走到；等价于每个可读守卫的存续核仍可读（[JointKernel.lean](../../../formal/Dao/Core/JointKernel.lean#L249)）。 |
| **`RecallLift`**（无忘） | `〔已证 / 可证推论〕` | $T \cdot E \subseteq E \cdot T$ | $\forall B,\; C(LB) \subseteq L(CB)$ | 走到终点后换同读替身，该**具体终点**能从某个同读起点走到；等价于对一切守卫都有 $K(V(G)) = J(G)$。 |
| **`FiberLift`**（`AsWhole`） | `〔已证 / 可证推论〕` | $\forall a,\; E \cdot R_a \subseteq R_a \cdot E$ | 一步定向版 `ReachLift` | 同读起点沿同一动作都能实现相同的**后继读数**（商过程一步可从指定起点展开）。 |
| **满纤维保持判据** | `〔可证推论〕` | $\forall a,\; R_a \cdot E \subseteq E \cdot R_a$ | 一步定向版 `RecallLift` | **对每个饱和 $B$，$\mathrm{Post}_a(B)$ 仍饱和 $\iff$ 每个非空后验 $U_{a,o}(B)$ 都等于整条新纤维 $F_o$。** |

> [!WARNING]
> **关键反例〔可证推论〕：** `FiberLift`（甚至加上无标签的 `ReachLift` 和 `RecallLift`）**都推不出满纤维保持**！
> 取两状态 $\{0, 1\}$、常值窗 $q(0)=q(1)=*$、唯一确定性动作 $f(0)=f(1)=0$。这里 `FiberLift`、`ReachLift`、`RecallLift` 全部成立，但满纤维 $\{0,1\}$ 走一步立刻坍缩成严格真子集 $\{0\} \subsetneq F_*$。**只有 $R_a \cdot E \subseteq E \cdot R_a$ 才是「忘掉历史不丢任何当前状态性质信息」的精确充要条件。**
> 此外，[MarginTransfer.lean](../../../formal/Dao/Core/MarginTransfer.lean#L328) 的双环反例 `ringsHistoriesApart` 说明：即使满足 `ReachLift`，历史读者仍可在越线前凭一步读数差别认出自己在哪个环。

### 5.3 后向安全性、博弈量词交替与记忆的严格价值

`〔可证推论 / 已证〕` 全观测防死锁的可控前像是：

$$\mathrm{CPre}_S(X) \;=\; \{s \mid \exists a,\; (\exists t,\, s R_a t) \land (\forall t,\, s R_a t \Rightarrow t \in X)\}$$

进入部分观测后，主体必须对整个当前信念 $B$ 选出**同一个动作** $a$。令 $\mathrm{Adm}(B, a) \iff \forall s \in B,\, \exists t,\, s R_a t$，在信念族 $\mathcal{W}$ 上定义：

$$\mathrm{CPre}_{\mathcal{B}}(\mathcal{W})(B) \;\iff\; \exists a,\; \mathrm{Adm}(B, a) \land \forall o,\; \bigl(U_{a,o}(B) \neq \varnothing \Rightarrow U_{a,o}(B) \in \mathcal{W}\bigr)$$

于是部分观测安全博弈的最大不变核（**获胜信念族**）为：

$$\mathcal{W}_G \;=\; \nu \mathcalW}.\,\bigl\{B \mid B \subseteq G \land \mathrm{CPre}_{\mathcal{B}}(\mathcal{W})(B)\bigr\}$$

- **量词次序不可换**：$\exists a$ 必须在 $\forall o$ 之前（否则主体看过结果再选动作），也必须在 $\forall s \in B$ 之外（否则主体偷看了隐藏状态）。这里的「交替」是一步内的博弈量词交替；安全目标本身只需一个大极 $\nu$。
- `〔已证〕` [Synthesis.lean](../../../formal/Dao/Analysis/Synthesis.lean#L1943-L2335) 的 `guardOp`、`winningBeliefIffSafePolicy` 与 `finGuardStepStabilizes` 已在 Rank 1（含经典公理）证明了 $B_0 \in \mathcal{W}_G \iff$ 存在安全且不死锁的观测历史策略，以及有限状态上至多 $2^{|S|}$ 步稳定。

**记忆的严格价值反例（无记忆策略 vs 信念策略严格分离）`〔可证推论〕`：**
构造动作集 $\{0,1\}$（每态两动作皆可用）、守卫排除「坏终点」：
- 起点 $i$（读作「开始」）：任一动作由环境非确定进入 $r_0$ 或 $r_1$；
- $r_j$（读作「明示 $j$」）：任一动作进入 $x_j$；
- $x_0, x_1$（**都读作「现在选」**）：在 $x_j$ 出动作 $j$ 到好终点，出 $1-j$ 到坏终点；
- 好/坏终点各自自环。

从 $i$ 出发到「现在选」时，**记住上一读数的信念策略**持有 $\{x_0\}$ 或 $\{x_1\}$，永远安全；而**任何无记忆策略 $\pi : O \to A$**（哪怕额外知道当前步数！）在「现在选」处只能给同一个动作，必被环境击穿。

### 5.4 主动探测、最粗修补窗与延展条件

1. **一步主动探测（Dual Control）`〔可证推论〕`**：记状态 $s$ 在动作 $a$ 下的可能回读为 $Y_a(s) = \{q(t) \mid s R_a t\}$。当 $a$ 对同读候选 $s, t$ 均可用时：
   $$Y_a(s) \cap Y_a(t) = \varnothing$$
   恰好保证一次实验后**必然分开**原来是 $s$ 还是 $t$（确定性转移下化为 $q(f_a(s)) \neq q(f_a(t))$）。若要求探测安全，还须使当前整个信念的所有后继守线并落入 $\mathcal{W}_G$。动作由此同时改变世界状态与未来信息。库中已有概率版 `passiveVsActiveSeparation`（[Synthesis.lean](../../../formal/Dao/Analysis/Synthesis.lean#L1389)）与时间硬期限版 `samplingDeadlineInstance`（[LandedCatch.lean](../../../formal/Dao/Core/LandedCatch.lean#L417)）。
2. **何时继续实验 vs 何时必须换窗 `〔可证推论〕`**：一步分不开仍可能两步分开；但若两态相差一个隐藏位且所有允许动作的可见转移完全匹配，则对历史长度归纳，**旧接口内任何历史策略都无法分开它们**——此时若目标按隐藏位分裂，唯一出路是更换/细化窗。
3. **治好一次 `FiberSplit` 的最粗修补窗 `〔可证推论 / 已证〕`**：若目标 $H$ 可由可靠布尔探针 $p : S \to \mathrm{Bool}$ 判定，则新窗
   $$q'(s) = \bigl(q(s),\, p(s)\bigr)$$
   是同一载体上「保留旧读数且能精确读出 $p$」的**最粗细化**（任何具备此能力的窗都至少与 $q'$ 一样细）。[Openness.lean](../../../formal/Dao/Core/Openness.lean#L801-L866) 的 `endogenousGenesisOfAgreeWitness` 与 `endogenousHistoryGenesis` 已将「裂口见证 + 探针（或动作词探针）→ 打破封闭的新阶段扩展」零公理形式化。
4. **有限终止 vs 无止境延展的双模型 `〔可证推论 / 已证〕`**：
   - 有限 $n$ 态、初始 $k$ 块：每次严格细化至少多一块，至多严格细化 $n-k$ 次；
   - 无限二进制流、左移、窗只读首位：对**初态**每步将前缀类一分为二，永无止境；但对**当前状态**，当前信念始终等于当前原始纤维 $F_{o_t}$——**同一系统里，历史知识可无限增长，而当下状态的分辨率恒定不变**。
   - [Openness.lean](../../../formal/Dao/Core/Openness.lean#L122) 的 `Unfolds` 同样明写无穷延展的三项前提（`keeps`、`chases`、`Moves`），并非无条件成立。

---

## 六、对本轮共识的五道防线（自审与收紧）

1. **防线一 `〔已证〕`：「身不裂」不等于停在同一根纤维里。** 应严格表述为「运行始终留在身内，且身对它所包含的每一条观测纤维饱和」（见 `LivingUnit.stationRunsForever`）。
2. **防线二 `〔论证〕`：「绝对不动点」须区分三层。** 状态不动点（$s=f(s)$）、算子不动集（$\Phi(W)=W$）、跨实例结构母律（对所有实例成立的定理）；所谓「真正不动的是母律」指的是第三层。
3. **防线三 `〔已证不可能〕`：绝不能把 `observedProcess` 当作控制者可直接执行的系统。** `loopOrDead`（`observedLiveNotJointLive`）已证明商过程永动时原系统活联合核可以为空。
4. **防线四 `〔可证推论〕`：区分「没分出来」的三个强度。** 一步未分（可能两步分） vs 全实验族不可分（`缺`） vs 预算内未搜到见证（`未`）。构造性上，从「性质未闭」抽出具体分裂对需要有限覆盖与可判定性（[Observation.lean](../../../formal/Dao/Core/Observation.lean#L190) `fiberSplitIffNotClosed`）。
5. **防线五 `〔开放〕`：「知识不断延展」作为框架成立，作为普遍动力学预言还差三件见证。** 每次具体延展须指明：(i) 哪一对相容历史在目标上分裂；(ii) 哪一个可实施实验或新读面能分开它们；(iii) 它是否赶得上不可逆决定。
   - **项目最尖锐的专属研究交点**正在此处：**把「历史可分辨的最早时刻」（`LandedCatch.catchHistoryDeadline`）、「仍可行动的最晚时刻」、与「取得信息的资源代价」（`MarginTransfer.offsetUsedBreaches`）装进同一个模型**，并辨认哪些真实系统落入其中。

---

## 七、工程建议：最值得优先进入零公理 `Dao.Core` 的三条母律

以下三条全部对应标准理论的零公理（`Init`-only）形式化，直接把 `Dao.Core`（`Unfolding` / `Observation` / `Persistence` / `JointKernel`）与 `Dao.Analysis.Synthesis` 的一般理论精确接合起来，同时严守零公理分界：

| 优先级 | 母律名称 | 精确陈述（逐点 `↔`） | 补上的核心缺口 |
|---|---|---|---|
| **1（首选）** | **满纤维更新充要判据** | 对给定动作 $a$，$R_a \cdot E \subseteq E \cdot R_a$ $\iff$ 对每个 $E$-饱和的 $B$，$\mathrm{Post}_a(B)$ 仍 $E$-饱和 $\iff$ 每个非空 $U_{a,o}(B) = F_o$。 | 精确回答「何时丢弃历史不丢任何当前状态信息」，并配两态反例严格区分于 `FiberLift`。 |
| **2** | **记录滤波语义与前–后向伴随** | (a) $B_h(s) \leftrightarrow \exists \rho$ 从先验实现 $h$ 且终于 $s$；(b) $U_{a,o}(B) \subseteq X \iff B \subseteq [R_a] (F_o \Rightarrow X)$。 | 零公理建起前向历史滤波，并通过单行伴随直接接到 Core 的 `Box` 模态家族。 |
| **3** | **显式选动作器的信念安全证书** | 给定信念族 $W$、$B_0 \in W$ 与显式选择器 $\alpha$：若每个 $B \in W$ 均在 $G$ 内、$\alpha(B)$ 在 $B$ 上处处可用且每个非空 $U_{\alpha(B),o}(B) \in W$，则沿 $\alpha$ 的一切相容记录安全且不死锁；反之，安全历史策略的可达信念族是 `guardOp` 的后不动点。 | 用显式选择器避开 `Classical.choice`，复用 Core 的 `gfpGreatest`，把 `Analysis.Synthesis` 的一般结论以零公理骨架接回 Core。 |

---

*核验范围：本地 `main` 源码（`formal/Dao/Core/*` 与 `formal/Dao/Analysis/Synthesis.lean`）及 `Dao/Test/Axioms.lean` 只读核查；交叉由 Codex Astra（`gpt-6.2-astra/xhigh`，63 条只读命令）独立推演并核对所有关键行号。本轮未修改任何仓库文件，未运行 Lean 构建或全量测试套件。*
