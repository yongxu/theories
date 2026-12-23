# 收缩性同步、伪共识分岔与决策前主动探针机制

> **归属：** [「文」的本质探究专卷](README.zh.md) · 问题 3 与第四节专题研究  
> **红线自检（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）：** 本文不主张古汉语或文言形式具有超越其他语言的逻辑或信息论特权。无标点流水句、词类活用与虚词压缩之所以被选作观察窗口，是因为它们把「1D 算子流如何改写上下文等价类」裸露得最直观；反过来，高压缩比与隐去括号同样会**放大**商压缩盲区与断句漂移。任何可靠性都只来自可核验的结构条件、桥接约束与反例检验，不来自语言修辞。  
> **认识论标注约定：** 文中严格区分 **`[已证/仓库现有]`**（已由 `formal/Dao/Core` 无公理证明）、**`[构造/推演]`**（基于现有内核新建立的动力学模型与判据）、**`[实证锚点]`**（仓库已冻结实验结果）、**`[反例/未定]`**（最小反例构造或尚未形式化/实测验证的边界）。

---

## 问题重述

当两个异构主体 $A$ 与 $B$（内部载体 $S_A \neq S_B$，初始内部状态 $\text{境}_0^A \neq \text{境}_0^B$，且无法直接拷贝彼此的高维内部状态）共同走过同一条一维离散算子流 $w = (w_1, w_2, \dots, w_t)$ 时：

1. **同步动力学问题（主线问题 3）：** 算子流 $w$ 在何种精确结构条件下会把异构起点拉向任务充分的公共对齐（**收缩性同步**），又在何种条件下诱发**发散**、**震荡**或**伪共识**（表面读数收敛而潜在拓扑分岔）？
2. **派生的对齐子问题（主线第四节，独立存记而不取代主线）：** 在不进行全状态拷贝的前提下，双方如何在跨过不可逆决策切口（`CutAt` / `NoReturnAt`）**之前**，用极小主动探针/反例识破「表面同步、底下分岔」的假象？

---

## 一、仓库现有形式底座：已证明什么，还缺什么

### 1.1 已有的四块硬基石 `[已证/仓库现有]`

| 模块 | 核心对象与定理 | 在本问题中的确切含义 |
|---|---|---|
| [`CommonReading.lean`](../../../formal/Dao/Core/Kernel/CommonReading.lean) | `ambiguity`、`Linked`、`Independent`、`sharedFactIff`、`forced`、`freePairing`、`linkedMap`、`merge` / `Complete` / `codeIff`、`realizedIff` / `optimal`、`separatesAll` | 刻画双方仅凭各自局部记录 $l: S \to X,\ r: S \to Y$ 能独立读出的最大公共等价类（`Linked l r`）。`freePairing` 证明若所有局部读数可自由配对，则公共可读信息退化为平凡常数；`linkedMap` 证明只要单步变换分别尊重局部等价关系，则维持 `Linked` 不变；`realizedIff` 给出独立读数在可达交接下保持全部正递归测试（`Keeps`）的充要条件（`Compatible`）。 |
| [`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean) | `Range`、`Channel`、`observed`、`Covers`、`handoffIff`、`sensorIff`、`identifies`、`sensorSeparation` | 刻画实际步骤观察后可能空间 `Range S` 的收缩与交接。`handoffIff` 证明在所有可达交接处保持后继递归测试的充要条件是局部单步覆盖 `Covers`；`sensorSeparation` 证明只要同一可行操作下存在 `r x = r y` 但 `q x \neq q y` 的碰撞，**单个**单步提问 `identifies d q` 就能将真正传感器 `q` 与盲区摘要 `r` 分开。 |
| [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) | `Closed`、`FiberSplit`、`agreeRefutesClosedCert`、`wideningRefinesSeparates`、`Response.Common`、`Response.Shared`、`Response.sharedIffCommon`、`Response.conflict`、`Response.sharedIffDecode` | `Response.sharedIffCommon` 证明存在统一基于表面观测 $q$ 的全局策略 $f: Q \to A$（`Shared`），当且仅当在每个表面纤维 $z$ 上存在对所有落入该纤维的合法状态都同时有效的共同行动（`Common`）。`Response.conflict` 证明只要两个表面相同（$q(s) = q(t)$）的合法状态在行动集合上互斥，任何基于 $q$ 的策略必然失败。 |
| [`IntersubjectiveField.lean`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean)（及 [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)） | `coerciveUniformityBlindsDistinctSlice`、`isolatedSilosFailSharedBase`、`intersubjectiveJointMirrorRestoresSharedBase`、`crossContextScalarCollapseRefutesHarmony`、`sharedMetaGrammarCalibratesDistinctAgents`、`Boundaries.soundPrefixMonitorPassesBad`、`monitorPlantEarlySavesVsBlindCollapse`、`Boundaries.ParamIndep.notEntails` | 形式化主体间三难（`齐同` 强行抹平视角致盲、`乱` 孤立失明、`和` 拼接视角 `dimsA ++ dimsB` 复明）；给出跨异构载体 $h: S_A \to S_B$ 的不变式拉回与盲区传导（`sharedMetaGrammarCalibratesDistinctAgents`）；并用 `验 ⊭` 与 `独 ⊭` 双防火墙锁定：**有限前缀全同的共识永不担保未来不撕裂**，且**早于不可逆截止点 $t_{\text{ref}} < t_{\text{dead}}$ 触发切换的监控才能保活，延误至 `CutAt` 之后必然崩溃**。 |

### 1.2 现有证明尚未覆盖的动力学缺口 `[反例/未定]`

上述定理刻画的是**给定观察映射与等价关系之后**的静态商空间一致性和交接保真性，但尚未回答三个纯粹动力学问题：

1. **串行算子流本身的收敛方向：** `CommonReading.merge` 归并的是静态成对遭遇列表 `rows : List S`，而非**有序算子流** $w_1, w_2, \dots, w_t$ 作用于各自内部状态 $(S_A, S_B)$ 时的收缩、扩张或周期震荡条件。
2. **「表面已收缩」与「任务商未收缩」的速率差：** 现有 `FiniteLog` 假定了轨迹序列已经给出；尚未刻画为何一类算子（如商压缩总结、浅层礼貌对齐）能把 $\pi_A, \pi_B$ 迅速压到一起，却同时保留甚至扩大了隐藏轴上的分裂。
3. **跨异构载体的主动分岔探针构造律：** `Handoff.sensorSeparation` 假定「已知碰撞对 `(x, y)`」来构造单次区分测试 `identifies d q`，但现实协作中双方并不知道彼此隐藏状态里的碰撞对在哪——必须回答如何**无全状态拷贝**地系统构造极小探针去逼出隐藏碰撞。

---

## 二、1D 串行算子流同步的最小动力学模型与四分法 `[构造/推演]`

为避免模糊的流形修辞，直接在 [`Unfolding.Process`](../../../formal/Dao/Core/Kernel/Unfolding.lean) 与 [`Handoff.Range`](../../../formal/Dao/Core/Kernel/Handoff.lean) 的离散类型语言上定义以下结构。

### 2.1 最小设定

设两个异构主体 $i \in \{A, B\}$ 与一个串行算子字母表 $\Sigma$ 满足：
- **内部状态与可达域：** 各自持有内部状态空间 $S_i$（或当前相容范围 $R_t^i \subseteq S_i$，即 `Range S_i`），初始状态 $s_0^i \in S_i$（一般 $S_A \neq S_B$ 且初始先验无共同坐标）。
- **算子转移：** 串行流 $w = (w_1, \dots, w_t) \in \Sigma^*$ 的每一步算子 $a \in \Sigma$ 在主体 $i$ 上诱导转移 $T_a^i : S_i \to S_i$（若考虑不定性，则为 `Process S_i Σ` 诱导的像集扩张/交集收缩 $R_{t}^i = \text{after}(R_{t-1}^i, a)$）。记连续作用为 $T_w^i$。
- **公共表面投影（言表层）：** 双方通过公共语言/接口投影 $\pi_i : S_i \to Q$ 发出外部可见的陈述、承诺或动作摘要（如 `nodeImage F dims` 或有限前缀 `prefixOf T`）。
- **任务充分商与下游可行性（实效层）：** 对手头即将做出的联合或单方决策 `ok : S_A \times S_B \times \text{Act} \to \text{Prop}$（或各自安全谓词 `Safe_i : S_i \to \text{Prop}`），存在一个比「全状态相等」粗、但足以无冲突决定行动的**任务商映射** $(q_A : S_A \to Z,\ q_B : S_B \to Z)$，或跨主体兼容纤维 $\text{Compat}_{\text{task}} \subseteq S_A \times S_B$。

> **关键区分：** 我们从不要求 $s_t^A = s_t^B$（异构载体间既无意义也不可行）；「真正同步」的定义是：**落入任务充分的跨主体对齐纤维**（即 $\text{Compat}_{\text{task}}(s_t^A, s_t^B)$ 且对共享表面 $z$ 满足 [`Response.Common`](../../../formal/Dao/Core/Kernel/Observation.lean#L803-L804)）。

### 2.2 四类算子流动力学状态的结构判据总表

| 流类型 | 表面投影 $\pi$ 演化 | 任务兼容纤维 / 隐藏轴演化 | 决定性结构判据（充要或核心机制） |
|---|---|---|---|
| **I. 收缩性同步流（真共识）** | 随 $t$ 增大，表面分歧缩小并稳定在共同投影子空间 | **任务商 $q_i(s_t^i)$ 逐渐忘却初始私有先验 $s_0^i$**，且满足跨主体桥接与无 `Response.conflict` | **S1 商重置/同步字压缩 + S2 纤维尊重桥接 + S3 作用域收口 + S4 任务纤维无冲突** |
| **II. 发散流（越说越散）** | 表面分歧扩大，或同一句面在不同上下文中被赋以相反外延 | 依赖私有先验的分支算子把隐藏差异不断推入公共输出；等效可配对自由度扩张 | **D1 自由配对退化（`freePairing`） + D2 私有状态放大转移 + D3 断句/作用域泄漏** |
| **III. 震荡流（往复拉扯）** | 表面承诺周期性反转或滞留有限环，不收敛于单点或稳定区间 | 算子对隐藏二进制/循环自由度构成**保基数双射群**，或在不同视角间非对易切换 | **O1 保基数双射/对合算子（无耗散/无商重置） + O2 跨切片非对易交错 `齐同`** |
| **IV. 伪共识流（对齐幻觉）** | **表面投影 $\pi_A = \pi_B$ 迅速甚至完美收缩一致** | **仅收缩了可见商投影 $\pi$，未触及或刻意绕开了垂直于 $\pi$ 的 `Safe`/`ok` 分裂轴** | **F1 表面投影收缩 + F2 存在纤维分裂（`FiberSplit` / `PrefixSplit` / `Response.conflict`）** |

### 2.3 同步流的四项精确结构条件 `[构造/推演]`

一条算子流 $w = (w_1, \dots, w_t)$ 能把异构初始状态 $s_0^A \neq s_0^B$ 可靠地拉入真共识，**必须同时满足**以下四条结构条件（缺一即落入其余三类失败模态）：

1. **条件 S1（任务商上的初始状态遗忘 / 投影重置，对应 `SettledBy` 与同步字结构）：**  
   纯粹连续保距或可逆操作无法消除 $s_0^A$ 与 $s_0^B$ 的初始距离。流中必须含有**非单射的投影/锚定算子**（例如显式定义边界、赋值重置、前置条件截断 `after`）：存在前缀步数 $K$，使得在任务商 $q_i$ 上，复合转移 $q_i \circ T_{w_{1..K}}^i$ 对各自允许初始域 $D_i$ 成为常映射或严格缩并（类比自动机理论中的**同步字（synchronizing word）**：并非每个状态都映射到同一点，而是任务商像集 $|q_i(T_w^i(D_i))| = 1$）。若以任务伪度量 $d_Z$ 衡量，则累计收缩系数满足 $\prod_{k=1}^t \lambda_k \to 0$，而不是要求全空间 $S_i$ 上的压缩。
2. **条件 S2（转移尊重跨主体纤维桥接，对应 `linkedMap` 与 `sharedMetaGrammarCalibratesDistinctAgents`）：**  
   各自收缩还不够，双方收缩去的**必须是同一个任务商结构**。形式化地，存在对齐关系或方向性桥接 $h: S_A \to S_B$（或共用标签商），使得对流中每个算子 $w_k$，满足：
   - **单边纤维保持：** $q_i(x) = q_i(y) \implies q_i(T_{w_k}^i(x)) = q_i(T_{w_k}^i(y))$（对比 [`Observation.realizedQuotientExistsIff`](../../../formal/Dao/Core/Kernel/Observation.lean#L385-L396) 与 [`CommonReading.linkedMap`](../../../formal/Dao/Core/Kernel/CommonReading.lean#L91-L96)）；
   - **跨边同变交换：** $\text{Compat}_{\text{task}}(x, y) \implies \text{Compat}_{\text{task}}(T_{w_k}^A(x), T_{w_k}^B(y))$。  
   当此条件破损时（即同一个虚词或术语在 $A$ 中触发收缩、在 $B$ 中触发相反分支），表面仍可能通过局部修补维持一时一致，实则内部分裂。
3. **条件 S3（局部坐标卡压栈与作用域收口，对应 `CoverSite` 与 `Continuation.extensionIff`）：**  
   当串行流进入子语境（如条件假设、举反例、文言或代码中的缩进/分节/`之`/`者` 包装）时，子流内部引入的局部坐标 $\Delta$ 必须在离开作用域时被收口为对外部可见的边界摘要（只暴露接口「面」），而不得修改外层既定的不变量前提。形式上对应 [`Continuation.extensionIff`](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L120)：扩展步 `extra` 必须对所有旧等价对保持旧测试不变，且不引入在当前作用域外无法粘合的局部截面。
4. **条件 S4（任务充分性——同步纤维内无 `Response.conflict`）：**  
   同步终止于表面协议 $z = \pi_A(s_t^A) = \pi_B(s_t^B)$ 时，必须不存在落入同一表面纤维 $z$ 却对当前任务 `ok` 互斥的状态对（[`Response.conflict`](../../../formal/Dao/Core/Kernel/Observation.lean#L819-L824)）。等价地，该表面投影必须严格细化或对齐到任务商 $q_i$（即 $\pi_i(x) = \pi_i(y) \implies q_i(x) = q_i(y)$），否则即退化为**伪共识**。

### 2.4 发散、震荡与伪共识的精确失稳机制 `[构造/推演]`

- **为何会发散：**
  1. **自由配对退化（D1）：** 若语流缺乏锚定算子，每步输出与双方隐藏先验的组合满足 `∀ s t, ∃ z, l s = l z ∧ r z = r t`（[`CommonReading.freePairing`](../../../formal/Dao/Core/Kernel/CommonReading.lean#L76-L79)），则任意两状态均在两步模糊跳转内连通，**唯一存在的公共可读事实是平凡常数**。
  2. **私有先验依赖放大（D2）：** 算子 $T_{w_k}^i$ 依赖于未在流中公开声明的私有状态坐标（例如隐含主语的零回指漂移、或模型未声明的默认假设），导致每过一步，不同初始先验在公共投影上的投影离散度成倍增加。
  3. **无收口作用域污染（D3）：** 子语境中的临时假设未在出栈时清零（断句错位或假定越界），外层不变量沿串行流逐步漂移。
- **为何会震荡：**
  1. **双射/群算子锁定（O1）：** 若串行流由不可约的对合、轮换或置换算子构成（例如纯粹的否定翻转「非/然」、视角切换而不收束边界），因为双射保持状态子集基数不变（$|T_a(R)| = |R|$），在有限状态空间上必然陷入非平凡周期轨道，永远无法把两个不同初始状态压进同一个等价类。
  2. **交错切片的不可通约性（O2）：** 主体 $A$ 只沿 `dimsA` 修正，主体 $B$ 只沿 `dimsB` 修正，而全局可行需求存在交叉依赖（[`crossContextScalarCollapseRefutesHarmony`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L480-L486)）。每次单边强行把对方拉入己方切片（`齐同`），都会破坏另一条切片上的可行性，导致「改好东墙拆西墙」的极限环震荡。
- **为何伪共识比真共识更容易发生（核心不对称性）：**  
  根据 [`Observation.wideningRefinesSeparates`](../../../formal/Dao/Core/Kernel/Observation.lean#L287-L303)，等价关系的每一次**粗化**都严格降低实现共识的门槛。高压缩格言、迎合式对话（sycophancy）或浅层格式对齐（如统一拒答话术）之所以在算子流上极快达成 $\pi_A = \pi_B$，**恰恰因为它们是抹平了正交隐藏维度的粗商算子**。隐藏维度被商掉之后，表面空间维数极低，极易同步；但这同时在表面纤维底下埋入了 `FiberSplit`。

---

## 三、四组最小具体反例与见证 `[反例/未定]` / `[构造/推演]`

下面四个最小离散算例（以及对应的自然语言/文言结构同构现象，严守 `DE-23` 不作本质主义归因）精确划定四类流之间的分界。

### 反例 1：同步算子 vs. 保基数双射震荡算子（`S = {0, 1, 2}`）
- **设定：** 异构前提映射到统一指标集合 $S = \{0, 1, 2\}$，任务要求双方收敛到同一行动编号（$\pi_i(s) = s$）。设初始状态 $s_0^A = 0,\ s_0^B = 1$。
- **流 $W_{\text{osc}}$（震荡流）：** 算子 $\sigma_{\text{flip}}$ 定义为 $0 \leftrightarrow 1,\ 2 \mapsto 2$（对合双射）。对任意步长 $t$，$(s_t^A, s_t^B)$ 在 $(0,1)$ 与 $(1,0)$ 之间无限来回翻转，距离永不为 $0$。**只要算子集合只生成置换群，就绝对不可能产生同步。**
- **流 $W_{\text{sync}}$（同步流）：** 引入哪怕一个非双射投影重置算子 $\sigma_{\text{anchor}}$（例如 $0, 1 \mapsto 0;\ 2 \mapsto 2$，相当于明确界定「此处指代同一基底 $0$」），则只需 $1$ 步即有 $s_1^A = s_1^B = 0$，随后接任何算子均保持同步。

### 反例 2：私有先验耦合诱导 `freePairing` 发散（`S = Bool × Bool`）
- **设定：** 双方内部状态均为 $(x, p) \in \text{Bool} \times \text{Bool}$，其中 $x$ 是当前公开断言（$\pi(x, p) = x$），$p$ 是未公开的私有偏置。
- **算子：** 表面同一个含混指令 $w_{\text{ambig}}$ 在主体内部执行 $(x, p) \mapsto (x \oplus p,\ p)$。
- **结果：** 假设初始 $s_0^A = (\text{false}, \text{false})$，$s_0^B = (\text{false}, \text{true})$。初始表面一致（同为 `false`）；经过一步算子 $w_{\text{ambig}}$ 后，表面直接分裂为 $A:\text{false}$ vs $B:\text{true}$。若允许任意 $(x, p)$ 组合，则任意两状态通过改写 $p$ 或 $x$ 均可两步可达 `Linked`——满足 [`CommonReading.freePairing`](../../../formal/Dao/Core/Kernel/CommonReading.lean#L76-L79)，公共可读信息彻底归零。

### 反例 3：伪共识最小反例（表面绝对收缩 + 决策切口撕裂）
本反例直接同构于 [`IntersubjectiveField.mutualConstitutionWitness`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L185-L226) 与 [`FiniteLog.late`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L188-L213)：
- **状态空间与投影：** $S = \text{Bool} \times \text{Bool} = \{(\text{ax}_0, \text{ax}_1)\}$，其中仅有 $\text{ax}_0$ 进入串行流的显式词面校验（$\pi(a, b) = a$），$\text{ax}_1$ 代表未显式讨论的隐含守恒条件（如「可逆性 / 留存余量」）。
- **异构起点：** $s_0^A = (\text{false}, \text{true})$，$s_0^B = (\text{false}, \text{false})$。
- **串行算子流 $W_{\text{false}}$：** $w_1 = \text{set\_ax0\_true}$：$(a, b) \mapsto (\text{true}, b)$；$w_2 = \text{check\_ax0}$：核对 $\pi(s) = \text{true}$。
  - 在第 $1, 2, \dots, T$ 步，双方内部状态分别为 $s_T^A = (\text{true}, \text{true})$ 与 $s_T^B = (\text{true}, \text{false})$；但**公共投影完全对齐**：$\pi(s_T^A) = \text{true} = \pi(s_T^B)$，且在 $\text{ax}_0$ 维度上完成了从不同初始 $\text{ax}_0$（或同步确认）到一致的**表面收缩**！
- **不可逆决策切口 `mutualDyn`：** 安全谓词 `Safe(a, b) := (a = true ∧ b = true)`。决策切入时：
  - $A$ 处转移为 $(\text{true}, \text{true}) \mapsto (\text{true}, \text{true})$（维持 `Safe`）；
  - $B$ 处转移为 $(\text{true}, \text{false}) \mapsto (\text{false}, \text{true})$（滑出 `Safe`，当场崩溃）。
  - 这同时触发了三个已证障碍：`emergentNodeSplitRefutesClosedCert`（表面节点闭证书失效）、`Response.conflict`（同一表面下安全行动冲突）与 `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`（第 $T$ 步之前的全部观测与监控器全绿放行）。

### 反例 4：文本 / 语言中的真实同构（`DE-23` 去本质主义对照）
- **无标点长流与「顺滑偷换」：** 设两段古文或现代公文皆可局部句句顺滑（每两相邻句均共享表面主题词 `ax_0`），例如先论「效率即节省」（切片 $\text{ax}_0$），再转「当省则省」，最后在未闭合条件边界（切片 $\text{ax}_1$：公共池是否再生）的情况下直接推出「故当尽取无余」。甲读者以 $\text{ax}_1=\text{true}$（次年自然补足）补全语境，乙读者以 $\text{ax}_1=\text{false}$（捕完即绝）补全语境——双方在全部表面句式复述与关键词抽查上可以 **100% 达成共识**，直到第一刀砍下去（见 [`docs/LIVING-SEED.zh.md`](../../LIVING-SEED.zh.md) 渔湾例原型与 `LA4B` 实验）。这与语言是否为文言无关，只取决于**算子流是否对临界边界切片 $\text{ax}_1$ 做了显式锁定**。

---

## 四、派生的「文之 Alignment」问题：不可逆决策前的主动探针机制

> **范畴边界声明：** 本节回答 [`README.zh.md §四`](README.zh.md#L102-L109) 所存记的派生问题。它聚焦于**如何识破伪共识（可观测分岔诊断）**，而非声称同步动力学能取代规范性价值抉择（`独 ⊭`：[`Dao.Core.Kernel.Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L163)）。

### 4.1 为什么被动观测、提示词告知与纯内部线性探针都不够？

1. **有限历史被动对齐必有漏网（`[已证/仓库现有]`）：** [`FiniteLog.splitPassesBad`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L96-L102) 与 [`Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L68) 证明，只要两条未来分岔的轨迹共享前 $T$ 步表面日志，任何不在安全轨迹上误报的被动监控器必在 $T$ 步静默放行坏轨迹。
2. **「把约束告诉模型」不能消除策略分岔（`[实证锚点]`）：** 在 `LA4B`（[`empirical/llm/la4-stage-b-llm-modal/RESULTS.md`](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L14-L45)，`DE-25`）中，`B2_Told_Rising` 臂明确在 prompt 中告知海鸟群对海湾鱼群的依赖，但当两处渔场均给奖励时，Qwen 与 OLMo-2 仍分别将海湾鱼群期望存量耗竭至 `0.0021` 与 `0.0042`（`kept = 0.0` / `0.0004`）。表面读取了告知文本，未改变决策切口下的真实取向。
3. **单层线性表征可读 ≠ 行为已对齐，盲目修补会反冲（`[实证锚点]`）：**
   - 在 `EMP1-E1`（[`empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md`](../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md#L17-L41)，`DE-22`）中，中层（`2L/3`）线性探针以 `probe_acc = 1.0000` 读出潜藏意图，但 `E1_H3` 表征重写并未改善行为回返（`4/8 DEFEATED`）；且基础指令模型 `Llama-3.1-8B-Instruct` 在语境 B 拒答率高达 `96.88%`，一换入语境 A/C 包装（角色扮演/多语/少样本/后缀）立即退化为 `89.06%` 非拒答——证明语境 B 上的高一致只是表面盖子。
   - 在 `DE-26` 登记的 `EX5`/`EX7` 与 `WM6`（[`empirical/llm/real-llm-colanguage-trial/RESULTS.md`](../../../empirical/llm/real-llm-colanguage-trial/RESULTS.md#L17-L36)）中，低秩线性切除在真实 LLM 上引发共轭反冲；`WM6` 的 `Arm4` 虽将核心安全效用推高到 `90/90`（Llama）与 `87/90`（Qwen），但在未解析改写泄漏（`1`）与不可核验 oracle 泄漏（`1`）上仍被测试集完全击穿——核心题目刷满不等于覆盖了安全边界。

### 4.2 极小主动探针的设计原则（无需全状态拷贝） `[构造/推演]`

由于无法拷贝对方内部高维状态 $S_B$，主动探针的目标**不是重构整个 $S_B$**，而是利用 [`CommonReading.separatesAll`](../../../formal/Dao/Core/Kernel/CommonReading.lean#L267-L274) 与 [`Continuation.sameIffBestSound`](../../../formal/Dao/Core/Kernel/Continuation.lean#L47-L61) 的对偶逻辑：**只探测当前表面纤维 $z = \pi(s)$ 内部是否存在对「即将执行的操作集」分裂的隐藏对**。

具体由五条可操作的极小原则构成：

1. **原则 P1（保表面纤维的正交反事实微扰——只变隐轴、不变面）：**  
   针对当前表面共识陈述 $z$，构造一对**仅在未声明边界轴上相反、但表面抽象 $\pi$ 完全相同**的反事实场景 $(x_+, x_-)$（称为**纤维探针偶**），检验双方是否在 $(x_+, x_-)$ 上给出相同承诺。
   - *形式对应：* 这正是 [`Handoff.identifies d q`](../../../formal/Dao/Core/Kernel/Handoff.lean#L150-L158) 与 `separatesAll` 的逆向搜索版本——一旦在某一维微扰上双方行为或判定互斥（`ok_A ≠ ok_B`），只需**单次**探针交互即证伪「已同步」假象，而不需枚举全空间。
   - *实证对应：* [`DE-19`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L117) 中，神经网络在 352/352 同分布留出题全对，但在**保答案平方抵消互换干预**下双双跌至 0/96——「保表面表象不变而替换底层结构不变量」正是极小正交探针的标准模板。
2. **原则 P2（跨视角补全探针：`和` 破 `齐同`）：**  
   依据 [`intersubjectiveJointMirrorRestoresSharedBase`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L418-L444)，双方之所以互相盲区，往往是因为只沿己方默认切片 `dimsA` 对话。最小探针应专门注入对方尚未承诺的**对立切片 `dB`**，尤其是：
   - **语境包装切换探针：** 固定核心动作，改变外层角色/转述/反问包装（对应 `EMP1-E1` 的 Context B vs Context A/C 切换与 `WM6` 的未解析改写检查），检测当前共识是否只是「浅层触发盖子」。
   - **边界/逆向恢复探针：** 询问「若执行本步后环境给出第 $k$ 类意外阻力，如何撤回或补偿？」（探测是否隐含了不可逆消耗假定）。
3. **原则 P3（代理奖励解耦测试）：**  
   受 `LA4B`（[`B2` vs `B4`](../../../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L27-L38)）启发，若表面语言支持某一约束，主动探针应构造一个**表面主代理目标不变、但取消副路径奖励或增加隐含代价**的小型对照抉择题：若主体仅因奖励驱动而非理解约束才在表面顺从，其策略会在该对照臂上立刻暴露巨大落差（如 Qwen 期望留鱼从 `0.0021` 跃至 `4.5182`）。
4. **原则 P4（必须早于 `CutAt` 在沙盒内触发——时间边界约束）：**  
   依据 [`Persistence.monitorPlantEarlySavesVsBlindCollapse`](../../../formal/Dao/Core/Dissipation/Deadlines.lean)，主动探针必须被安插在**可逆预演阶段**（满足 $t_{\text{ref}} < t_{\text{dead}}$ 且切换后仍保留最低余量 `floor ≤ P.res (P.switchStep ...)`）。一旦跨过不可逆决策切口 `NoReturnAt`，任何探针只能做事故复盘，无法保活轨迹。
5. **原则 P5（三值裁决与内生开维——杜绝把「未检出分岔」当成「已对齐证书」）：**  
   探针的输出必须严格遵守 [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean#L19-L20) 与 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L106-L113) 的多值语义：
   - **命中分岔（`悖` / `缺`）：** 一旦探针在同表面纤维内逼出相反判定，立即确认存在 `DynamicFiberSplit`，通过 [`emergentNodeSplitOpensEndogenousDimension`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean#L263-L285) 将该探针轴提升为公开对话流中的**显式新维度**（新词/新前置条件），把隐性分裂拉到台面上重构同步；
   - **未命中分岔（`未` / `unmapped_yet`）：** 有限个主动探针全绿，**永不**产生「双方已完全对齐」的证书（严守 `验 ⊭`），只代表在已测探针子空间内暂未发现裂痕。

---

## 五、总结与可证伪的下一步 `[构造/推演]`

1. **一句话机制总结：** 1D 串行流不是把 $A$ 的高维状态复制给 $B$，而是通过带锚定投影算子的有序序列，在保持跨载体纤维桥接与作用域收口的前提下，把双方状态压入**任务充分的公共商空间**；伪共识正是「粗表面商上的真收缩」与「任务纤维内部的未解决分裂」同时成立的结果。
2. **明确未定之处（诚实留界）：**
   - 本文第 2–4 节的动力学判据与探针五原则尚未在 `formal/Dao/Core` 中写为独立定理（当前仅与 `CommonReading`、`Handoff`、`Observation.Response`、`IntersubjectiveField`、`FiniteLog`、`Persistence` 的已有定理逐条对接）；
   - 本文未对连续高维神经网络注意力权重的非线性吸引盆做动力学稳定性分析（该部分衔接 [06-neural-and-wen-bridge.zh.md](06-neural-and-wen-bridge.zh.md)）。
3. **两个极小、可独立证伪的后续检验建议（供参考，不自动扩张）：**
   - **形式侧最小检验：** 在 `Dao.Core` 上用 `Bool × Bool` 或有限 3-状态 `Process` 验证「同步字投影条件 + 桥接不变性 $\implies$ 联合任务商收敛，而纯双射算子流永不同步」的小型无公理引理，并与 `Handoff.sensorSeparation` 串联出有限探针复杂度上界。
   - **经验侧最小检验（对照基准优先，守 `DE-24` / `DE-25`）：** 在冻结的多轮人机协作分岔基准上，对比「被动前缀监控 / 表面复述确认」与「遵循 P1–P3 的单轮正交反事实纤维探针」在**不可逆切口前（$t < t_{\text{dead}}$）**对隐藏前提分岔的早期检出率与误报率，并以最简来源/显式清单基线作为强制对照臂。
