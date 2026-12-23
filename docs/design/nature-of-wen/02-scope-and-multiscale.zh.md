# 「文」的多尺度作用域、局部坐标卡与非树粘合机制

> **角色：** 专题报告 02（作用域、多尺度嵌套与交叉粘合拓扑）  
> **红线自检（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）：** 本报告**不主张**古汉语或文言形态在逻辑或信息论上优于其他语言。缩进代码块、西文括号从句、竹简换行与文言虚词，本质上是**同一底层作用域与覆盖粘合机制的不同表层编码**——各有代价（显式定界减少断句歧义但提高局部冗余；文言省略显式定界符从而将「覆盖划界与跨块粘合」裸露于表层，代之以更高的回指与切分歧义风险）。  
> **证据分级标记：**  
> - `[已证/仓库现有]`：在 `formal/Dao/Core/` 中已有 `0`-axiom Lean 定理支撑（本轮只读核验源码，未重跑全量构建）；  
> - `[构造/推演]`：本报告基于现有数学对象给出的形式化刻画与候选合成模型；  
> - `[实证锚点]`：真实文本/编程结构案例或仓库已有反例证人；  
> - `[反例/未定]`：尚未被形式模型覆盖的边界、反例或待检验假设。

---

## 一、1D 串行流如何制造多尺度与交叉拓扑

一维串行符号流（`w₁, w₂, …, wₜ`）自身只有全序索引 `0 < 1 < … < t`。它之所以能驱动高维、多尺度、甚至非树状的语义「境」变化，靠两类表层控制算子：**结构性断开（界）**与**功能性连接/手术算子（虚词）**。

### 1.1 四类结构性断开（从竹简到现代代码）

`[构造/推演]` 无论是古代介质还是现代文本，一维流上的视觉/物理断开都不是装饰，而是向接收端发出**切换或收口局部坐标卡（chart）**的指令：

| 表层断开形式 | 底层拓扑动作 | 开卡 / 算内 / 闭面 对应 | 等价的现代/形式编码 |
|---|---|---|---|
| **竹简换行 / 另起一简** | 重置或切出独立局部域，避免前简状态污染后简 | 物理介质强制给 `Patch` 划界；简末即默认边界 `面` | 物理分页、块级作用域 `{ … }` |
| **另起一行（分段）** | 结束当前局部演算并向公共主干提交截面（`GlobalSection` 候选） | 闭面回写：把行内展开收缩为可引用的稳定命题/状态 | 语句分号 `;`、段落切分 |
| **缩进（Indent / 抬头）** | 压栈进入高阶/从属局部域，维持可回退或受限写隔离 | 压入 `RehearsalFrame`（`enterRehearsal` / `enterTemporaryLens`），出缩进即 `rollback` 或收口为单一步长 | Python/Haskell 越位规则、块栈帧 |
| **章回 / 节次** | 大尺度换境与叙事重置；跨章回仅保留粗粒度接口（`horizon`） | 宏观尺度的 `compHorizon p₂ p₁` 切换或 `shiftWorldHorizon`（旧章局部 `S2` 守卫失效） | 模块边界、`namespace`、子程序接口 |

> `[实证锚点]`（非本质主义对照，[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）：Python 用缩进、`C/Lean` 用 `{}` 与 `namespace`、西文用括号与从句连词、古汉语用竹简分栏/抬头与虚词，解决的是同一个问题：**用一维位置控制多维状态的作用域与寿命**。差别仅在于「边界是显式字符定界，还是由语义/并行度隐式诱导」。

### 1.2 文言虚词作为非实词的拓扑手术算子

`[构造/推演]` 在操作语义上，实词提供局部状态载体或局部约束，而 `之、者、而、以、于、则、乃` 负责改变算子流如何连接、折叠或切换当前「境」的作用域。**注意：文言单字往往一词多义**（例如 `之` 既可是代词回指，也可是领属/取消句子独立性标记），下表按**拓扑功能角色**而非单字绝对一一对应刻画：

| 虚词（按功能角色） | 局部拓扑动作 | 对应的形式结构（在现有核或扩展模型中） |
|---|---|---|
| **`之`（名词化 / 主谓取消独立性）** | **商压与封口（Chart Closing / Nominalization）**：把一个展开的子过程/命题片压成单个可被外层当作论元挂载的「面」（`Outer` 句柄） | `p : State → Outer` 粗粒化投影；或 `StructMingCondensation` 中的 `qiIso : Q ≃ Code` 压缩 |
| **`之`（远距回指代词）** | **跨卡纤维绑定（Cross-Patch Reference）**：把当前位置指向先前某个已闭或未闭卡中留存的共享变量 | `CoverSite` 重叠点 `Claim` 上的公共值约束（非栈顶绑定，可跨句跨越） |
| **`者`（子集切分 / 角色提取）** | **纤维提取 / 子空间切片（Fiber / Subspace Slicing）**：按谓词 `P` 从流形/境域中切出满足者 `{x // P x}` 并封装为可指称边界 | `YunPreimage`（`p⁻¹(b)`）或 Σ-类型子集切分 `{s : S // P s}` |
| **`而`（顺接 / 转折 / 修饰偏置）** | **路径延拓与切向偏转（Path Continuation / Orientation Shift）**：保持同一外层主题域不变，沿连续或反向切向量接续下一动作 | 同一 `Patch` 内的序贯复合 `g ∘ f`；当表转折时改变切向符号（可诱发局部约束反转） |
| **`以`（工具 / 凭据 / 临时视角）** | **临时透镜压栈（Scoped Lens / Base Change）**：以某工具或局部视角 `h₁` 解释当前过程，出作用域后恢复原视域 `h₀` | `[已证/仓库现有]` `ScaleUnit.enterTemporaryLens` / `exitTemporaryLens`（M3） |
| **`于`（定位 / 关系锚定）** | **基点锚定（Anchor / Projection Coupling）**：把动作投射到指定坐标轴、场所或对象纤维上，确定作用通道 `Chan` | `ZiModularChannels` 的通道寻址 `intervene c a s` 与 `causalScope` 隔离 |
| **`则`（条件/因果边界跨越）** | **守卫触发跃迁（Guarded Transition / Threshold Jump）**：前件 `Patch₁` 收口满足条件时，跨临界边界切入后件 `Patch₂` | `SitOp.admits` 门控跃迁，或 `RehearsalFrame` 条件分支（`若…则…`） |
| **`乃`（紧接/逆转后之新境承接）** | **状态提交与视域切换（Commit & Horizon Shift）**：越过前置阻塞后不可逆地切换主状态或时间/认知相位 | 不可逆状态推进 + `shiftWorldHorizon`（不同于可回退的临时 `以`） |

`[反例/未定]` 若把上述虚词当成**唯一、无歧义的句法标签**，立刻会在古汉语真实语料中碰壁：例如「师之所为」与「吾见师之出而不见其入也」中的 `之` 分别承担关系化与取消句子独立性；「以」既可以是临时透镜（`以管窥天`），也可以是不可逆目的连词（`作《师说》以贻之`）。因此虚词只能提供**候选拓扑手术集**，最终采用哪一种必须与覆盖粘合（`CoverSite`）联立裁决。

---

## 二、「开局部坐标卡—算内—闭面粘回外流」的精确数学刻画

本节对照三种候选数学框架，并与仓库 [`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean)、[`Unit.lean`](../../../formal/Dao/Core/Kernel/Unit.lean)、[`MacroUnit.lean`](../../../formal/Dao/Core/Structure/MacroUnit.lean) 逐项对账。

### 2.1 仓库现有核心证明了什么、没证明什么 `[已证/仓库现有]`

仓库在零公理（`#[]` axioms）下已经把**多尺度单元与局部粘合**的大半地基打牢，但切分得非常克制：

1. **单尺度与多尺度耦合单元（[`Unit.lean`](../../../formal/Dao/Core/Kernel/Unit.lean)、[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean)、[`MacroUnit.lean`](../../../formal/Dao/Core/Structure/MacroUnit.lean)）：**
   - `Unit.Triple S A O` 把一个系统抽象为 `(proc : Process S A, window : S → O, guard : S → Prop)`；其核心对象 `Triple.body` 是 `JointKernel T.proc T.window T.liveGuard`——即在状态演化与观察窗纤维 `window a = window b` 双向跳跃下仍能活存的最大核。`Triple.AsWhole`（即 `FiberLift`）成立时，`Triple.bodyIffOuter` 证明内体精确等于外在观察过程 `T.outer` 的不变核。
   - `ScaleUnit.Zi` 在 `Triple` 之上增加了层级 `stratum`、模块化通道写隔离 `ZiModularChannels`（`coupledZiWriteIsolatedLift` 证明正交透镜可把局部写隔离提升至宏观）以及不可消去代谢账本 `OrderedScale`（`dissipativeUpper` 与 `ZiRetentive`）。
   - `ScaleUnit.CoupledZiWeb.toMacroZi` 与 `ziComposeEmergesMacroZi` 证明：**若干低尺度 `Zi` 耦合后可涌现出同类型的宏观 `Zi`**（`ziVerticalTwoStageIteration` 实证了 `0 ↠ 1 ↠ 2` 两级耦合迭代）。
   - **关键纠偏（[`MacroUnit.lean`](../../../formal/Dao/Core/Structure/MacroUnit.lean) §1, §5）：** `MacroUnit` 明确指出 `ScaleUnit.ziComposeEmergesMacroZi` 存在漏洞——`gatedComposesWithoutLift` 反例证明即便它成立，宏观读数上也可能不存在精确过程（因为允许的动作 `allowed` 在观察窗纤维上不是常数）。`MacroUnit.FramedWeb` 用三条精确前提修补了它：**P1 `ExactHorizon`**（提供动作与状态的双重 `FiberLift`）、**P2 `PooledBudget`**（总消耗不逾总供给）、**P3 `LocalStepsGlue`**（局部允许的动作可在图册上粘合）。在此三前提下，`webMacroKernelExact` 与 `webMacroBody` 给出精确等价。

2. **串行运行时栈帧与作用域（[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) §5 M1–M5）：**
   - `LinSection` 在宿主 `Zi` 内建起了一套低消耗的反事实演练截面：
   - **（M1 容量界）** `linHeadroomBoundsRehearsalDepth` 与 `linCrowdingBoundsBranchWidth` 从代谢余量 `storage - floor` 导出嵌套栈深 `frames.length` 与并发歧义分支数 `activeBranchSlots` 的联合上界。
   - **（M2 反事实压栈与卫生律）** `enterRehearsal` 压入 `RehearsalFrame`，`rollbackRehearsal` 弹栈恢复状态并保存宿主的 `ViableBasin`；同时 `linRollbackPreservesViabilityAndForkHygiene` 强制执行跨四壁的 `forkJoinLedger` 单调上升——**假言分支触及的 `闻` 或 `愿` 污染在退栈后绝不能洗白成纯 `理`（`IsCleanS1Ledger`）**。
   - **（M3 临时透镜 vs 永久移境）** `linTemporaryLensVsPermanentShift` 精确区分两类作用域边界：`enterTemporaryLens`（`以`）在 `exitTemporaryLens` 后完整恢复外层 `activeHorizon` 与 `S2` `LueGuard` 的 `intact = true`；而 `shiftWorldHorizon`（`移境`）永久将跨出旧视域的 `LueGuard` 标为 `intact = false`（不压回退栈）。
   - **（M4 歧义溢出失败关闭）** `AmbiguityPool` 的 `ambBind` 在候选分支超出容量 `cap` 时吸收为 `.ambiguityOverflow`，`adjudicateAmbiguity` 失败关闭至 `.openLocus`（`缺`），永不误放行 `.allow`（`ambiguityOverflowAbsorbingAndSound`）。
   - **（M5 `名` 凝结）** `StructMingCondensation` 把无环秩（`depRank < rank`）的稳定 `DynamicXiang` 双向同构（`CarrierBijection`）压缩为紧凑内部句柄 `Code`（`structMingTracksMacroXiang`），而 `CalibratedMingCondensation` 在视域漂移时，若视域内外两个状态编码相同，则可靠的判定在该编码上不能给 `allow`（`calibratedShiftBlocksAllow`；其中 `S1` 与 `S2` 两份数据互不相干，没有检验漂移对 `S1` 的影响）。

3. **多片图册与层论粘合（[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) §3、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) §2）：**
   - `HorizonAtlas` / `CoverSite` 定义了片 `Patch`、点/命题 `Claim/Point`、覆盖关系 `covers` 及局部容许性 `admissible / localValid`。
   - `HorizonAtlas.globalIffPairwiseAgree` 与 `globalGlueIffCompatCocone` 证明：在局部性 `AtlasLocal / localRespects` 下，**全局截面存在当且仅当存在两两重叠一致的兼容余锥 `CompatCocone`**。
   - `TwistHolonomy` 与 `twistHolonomyRefutesGlobalSection`（`mobiusAtlas` 3-环反例 `mobiusTricycleLocallyValidNoGlobal`）证明：局部可实现且每对相邻片重叠一致（`PairwiseOverlapConsistent`），全局仍可因闭环非平凡单值（holonomy 无不动点）而粘不上。

4. **尚未被仓库现有模型覆盖的空白（`[反例/未定]`）：**
   - 现有 `LinSection` 只有线性栈 `List (RehearsalFrame …)`，**没有处理非嵌套的重叠片段与跨句引用**；
   - 现有 `HorizonAtlas` / `CoverSite` / `FramedWeb` 刻画的是**空间或命题图册上的静态/单步同步粘合**，**尚未与 1D 串行流的位置索引演化（如后文反溯前文断句、非相邻片段在串行流中被延迟粘合）接通**；
   - [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L67) 明确提醒：语义上「前提语境（嵌套，用完即撤）」「世界状态（相继，提交就变）」「观察窗（商映射）」在纤维化中同构，但在数据结构上不可强行揉成一团。

---

### 2.2 三种数学框架的精密比较与「开卡—算内—闭面」的精确定义

`[构造/推演]` 设我们有一条 1D 串行流 `w : Fin T → Token`，驱动高维语义境空间 `S`。什么叫「开一张局部坐标卡、在卡内求解、再把边界（`面`）粘回外流」？下面逐一检验三大数学工具的表达力与盲区：

#### 候选 A：定界延续 / 栈帧（Delimited Continuations & Stack Frames）

- **精确表述：** 遇开界符（如 `indent`、括号、`若…`、`以…`），系统挂起外层延续 `κ : Outer → S_macro`，切入局部状态空间 `S_local` 并带入限制上下文 `Γ_local`。内部推演完成后通过 `shift/reset` 样式的定界返回（`rollbackRehearsal` 或 `exitTemporaryLens`）只把一个抽象边界值 `b : Outer`（即**`面`**）喂给 `κ`，同时丢弃或封存内部临时变量（`S_local \ ker(p)`）。
- **优势：** 天然匹配 `竹简换行/缩进`、`以` 临时透镜（M3）、`若…则` 反事实试探（M2），且能直接挂载仓库 `LinSection` 的代谢深度界（M1）与歧义容量界（M4）。
- **致命短板：** 它假设作用域是**良嵌套的 LIFO 栈（后开先闭）**。一旦出现**跨卡交叉**（后开的卡要引用先开的卡内部未收口的元素，或者两张卡互相交叠而非包含），纯定界延续/栈帧只能靠把状态提升为全局可变引用（立刻毁掉写隔离 `ZiWriteIsolated`）或指数级复制延续。

#### 候选 B：Operads / 层级超图（Operads & Hierarchical Hypergraphs）

- **精确表述：** 每个局部语块是一张带 $n$ 个输入端口和 1 个输出边界（`面`）的算子 `o ∈ O(n)`；多尺度嵌套就是 Operad 复合 `γ(o_outer; o_1, …, o_n)`，把子块的外边界（`面`）无缝塞入父块的槽位中。仓库的 `CoupledZiWeb.toMacroZi`（多个微 `Zi` 聚合成同型宏 `Zi`）在单层组合上具有明显的 Operad 风味（若把 `sites` 看作插槽、`localAct` 看作布线图 wiring diagram）。
- **优势：** 极其清晰地刻画**「同型自相似封装」**（内部微演化 + 局部写隔离 `coupledZiWriteIsolatedLift` → 对外表现为单个同型黑盒 `Zi`），完美解释为什么「章回/段落/子程序」收口成`面`之后可以被外层当作普通节点继续组合。
- **致命短板：** 树状 Operad（或自由严格对称单幺范畴的树分解）要求**子运算之间除了通过父节点端口显式传递外，彼此没有共享内部状态**。然而自然语言（尤其是文言文 `互文`、`跨句零回指`、`无标点多断句`）中，两个并列子句经常**在未收口前就横向共享多个隐藏纤维**，甚至在时间线上**交叉交织**。如果硬用 Operad 树硬塞，就会被迫把整个共享境复制成巨型连线（wiring diagram 退化为全连接图），失去树结构的局部性红利。

#### 候选 C：Grothendieck 纤维化与层论粘合（Fibrations, Pushforward-Pullback & Sheaf Gluing）

- **精确表述：**
  1. **纤维化与基变换（垂直多层 + 视域切换）：** 设观察/抽象投影为函子或映射序列 `S₀ —p₁→ S₁ —p₂→ S₂`（微域 → 中域 → 宏域）。
     - **开卡（Pullback / Reindexing $f^*$）：** 选定一个外层目标或视域切片 `b ∈ S₁`（或当前语境片 `Patch`），拉回其上的所有容许微观状态 `p₁⁻¹(b)`（`YunPreimage`），并在其上定义局部演化与守卫（`LueGuard`）。
     - **算内与垂直分解：** 在纤维内演算；仓库 `nestedPreimageFactorization`（`[已证/仓库现有]`）已证 `(p₂ ∘ p₁)⁻¹(c) ≃ ⊔_{b ∈ p₂⁻¹(c)} p₁⁻¹(b)`。
     - **闭面（Pushforward $f_*$ / Quotient Exactness）：** 把内部演化 `microNext` 和局部可行域 `A : S₀ → Prop` 往前推到边界 `S₁` 上（`pushforwardPred p₁ A b := ∃ s₀, p₁ s₀ = b ∧ A s₀`）。闭面**不丢失决定性矛盾**的充要条件，正是仓库已证的 **P1 `StaticXiang` / `DynamicXiang` / `ExactHorizon`**（`staticShieldingIffTwoLevelClosed`、`exactHorizonIffFiberLift`）与 **P3 `GlobalGlue`**。
  2. **水平覆盖与层粘合（`CoverSite` / `HorizonAtlas`）：** 1D 串行流上的一段结构并不必构成严格嵌套树，而是形成一组**可交叠的覆盖片（Patches）** `{U_k}` 覆盖索引/命题集 `Claim`。每张局部坐标卡给出一个局部截面 `σ_k ∈ LocalSection k`；把各卡粘回外流，就是要求在所有交叉重叠区 `U_k₁ ∩ U_k₂` 上达成一致（`CompatCocone`），从而唯一诱导全局截面（`glueOfCompatCoconeUnique`）。

#### 三者对比总表 `[构造/推演]`

| 维度 | 定界延续 / 栈帧 (`LinSection`) | Operads / 层级超图 (`CoupledZiWeb`) | 纤维化 + `CoverSite` 层粘合 |
|---|---|---|---|
| **「开卡」是什么** | 压入 `RehearsalFrame` 并切换 `activeHorizon` | 开启一个带边界端口的子图/子 `Zi` | 沿 `q⁻¹(b)` 拉回纤维，或在 `Patch` 上建局部截面 |
| **「算内」是什么** | 栈顶沙盒演化、受余量与容量门控（M1, M4） | 子网络耦合动力学（`siteStepConsistent`） | 纤维内推理 + 重叠区约束传播 |
| **「闭面」是什么** | 弹栈回退或提交；`forkJoinLedger` 防污染洗白（M2） | 商化成同型宏单元 `toMacroZi`（`Zi` 自相似） | 前推 `pushforwardPred` + `ExactHorizon`；`CompatCocone` 粘合 |
| **擅长处理** | 缩进、临时透镜 `以`、假设 `若…则`、资源/歧义熔断 | 多尺度黑盒封装、模块化写隔离 `ZiWriteIsolated` | 多断句覆盖、交叉引用共享、视域换基、`TwistHolonomy` 诊断 |
| **单独使用时的失效点** | **非嵌套交叉**（`互文`）、**延迟回溯定界**（`无标点多断句`） | **跨子树隐式共享**（`零回指`、`互文`） | 缺**计算成本/栈深界**（M1）、缺**不可逆提交/试探回退序**（M2） |

---

## 三、非树现象压力测试：刚性 CFG 与纯粹树模型在哪里崩溃

本节用四类真实语言现象测试上述模型，标明刚性上下文无关文法（CFG）/ 缩进树在何处崩断，并检验需要怎样的最小非树粘合结构。

### 3.1 四类非树现象的反例解剖 `[实证锚点]`

1. **流水句（Paratactic Topic-Chain Clauses）**
   - *例：*「日入而息，凿井而饮，帝力于我何有哉。」或《史记》常见长串：「项羽大怒，乃悉引兵渡河，皆沉船，破釜甑，烧庐舍，持三日粮，以示士卒必死，无一还心。」
   - *CFG/缩进树的失败处：* 刚性 CFG 必须给这一连串动作强行指定一棵唯一的二叉/多叉嵌套短语结构树（比如先结合前两句再结合第三句，还是右嵌套？），但实际上各个子句是在**同一主语/话题纤维上平铺串联的算子流**，彼此在语义上等价于对同一状态对象的相继状态更新（或并行条件累积），强加嵌套深度不仅多余，而且遇到中途主语悄悄漂移时会直接树结构错配。
   - *拓扑刻画：* 流水句对应**同一 `Horizon` 覆盖下的串联单步算子链**，而非层层压栈的 `RehearsalFrame`；只有遇到「以示…」「若…」才真正压入局部卡。

2. **互文（Interleaved / Cross-Cutting Parallelism）**
   - *例：*「秦时明月汉时关」（王昌龄）、「东西植松柏，左右种梧桐」（《孔雀东南飞》）、「将军百战死，壮士十年归」（《木兰诗》）、「主人下马客在船」（白居易）。
   - *CFG/缩进树的失败处：* 按词序切分，树结构强制把文本划为两个**不相交的子树** `T₁ = [秦时 明月]` 与 `T₂ = [汉时 关]`。但在语义上，两者构成的是一个**交叉乘积/对偶绑定** `(秦时 ⊕ 汉时) × (明月 ⊕ 关)`，或者 `(主人 ∧ 客) × (下马 ∧ 在船)`。若维持树的子树不交性（disjoint subtrees），要么产生错误的事实（「秦时的明月、汉时的关」），要么被迫在树外打满越界指针（即打破树公理）。
   - *拓扑刻画：* 互文恰恰是**两张在空间/角色索引上正交、但在共享语义维度（时、地、施事、受事）上交叠的 `Patch`**：
     - 设 `Claim = {时₁, 时₂, 物₁, 物₂}`（或 `{主人动作, 客动作, 下马处, 在船处}`）；
     - 句法邻接片 `P_left = {时₁, 物₁}`、`P_right = {时₂, 物₂}` 各自局部可读；
     - 平行结构诱导出交叉耦合片 `P_cross1 = {时₁, 时₂}`（共时/共历）与 `P_cross2 = {物₁, 物₂}`（共域/共处），以及对称绑定 `admissible`。**没有 `CoverSite` 式的非树交叉覆盖，仅靠嵌套括号或栈帧绝对粘不出正确语义。**

3. **跨句零回指与兼语漂移（Cross-Sentence Zero Anaphora & Pivot Drift）**
   - *例：*「公与之乘，战于长勺。公将鼓之。刿曰：『未可。』齐人三鼓。刿曰：『可矣。』齐师败绩。公将驰之。」（《左传·曹刿论战》）或「陈涉少时，尝与人佣耕，辍耕之垄上，怅恨久之，曰：『苟富贵，无相忘。』佣者笑而应曰：…」
   - *CFG/缩进树的失败处：* 句内「辍耕之垄上」「曰」没有任何显式主语 token，且对话之后「佣者笑而应曰」切换了施事，紧接着省略主语又可能回指前文或当前焦点。更棘手的是**兼语结构**（如「使之往」「命将击之」）：`之/将` 既是前一个动词的宾语（内层结束边界），又是后一个动词的施事（下一层开始起点）——两个相邻子句**共享同一个节点，既不是谁包含谁，也不是完全断开**。
   - *拓扑刻画：* 两个子句的局部坐标卡 `k₁, k₂` **在边界处重叠而非互斥**（`covers k₁ x ∧ covers k₂ x`），共享 `Claim = 焦点实体槽位`。若栈帧封闭过早（把局部变量彻底销毁），后续句子就永远找不到被指代者；若不加限制地保留所有旧状态，歧义候选数迅速触发 `ambiguityOverflow`（M4）。必须靠带显式重叠声明的 `CoverSite` + 有限容量焦点池（`AmbiguityPool`）协同工作。

4. **无标点多断句（Unpunctuated Ambiguous Segmentation）**
   - *例：* 经典句「民可使由之不可使知之」（至少有「民可使由之，不可使知之」vs「民可，使由之；不可，使知之」等断句），或民间笑话「下雨天留客天留人不留」。
   - *CFG/缩进树的失败处：* 刚性 CFG 默认分词和句界已经先验给定，或者在句界不确定时只能各自独立生成多棵互不沟通的解析树，无法在**同一个流载体上把「换一种断句」表达为「换一套覆盖（Cover）」并比较它们在哪里产生分裂**。
   - *拓扑刻画：* 设原始字流位置为 `0..N`。每一种断句方案就是一组覆盖 `0..N` 的区间片族 `𝒞 = {U₁, U₂, …}`（每片 `U_i` 对应一句或一读）。
     - 同一段局部字流可以同时属于方案 A 的 `U_i` 和方案 B 的 `V_j`；
     - 仅看局部片段（「天留人」或「不可使」），两套覆盖都可以满足 `LocalTriviality`（每片单独都说得通）；
     - 只有在引入外层语用/事实约束（或整句末的模态/否定闭环）形成 `CoverSite` 后，方案 A 与方案 B 才在全局粘合条件上分出真伪（`GlobalGlue` 成立 vs 形成矛盾），或者在现有信息下两套覆盖都存在 `GlobalGlue`——此时整个阅读界面诚实输出 `.openLocus`（`缺`）并列出分裂两方案，而非假装确定。

### 3.2 需要的最小非树粘合结构：`Fibrational Chart-Stream` `[构造/推演]`

上述四个反例共同指明：**任何纯树模型（纯 CFG、纯缩进栈、纯树状 Operad）都过窄；而任意超图或无界全局表又会失控（违背 M1/M4 与局部性）。**

我们所需的最小非树粘合结构，由仓库现有组件做最小增量拼接即可得到——记为 **纤维化覆盖算子流（Fibrational Chart-Stream）**：

1. **双层基空间（1D 串行流 + 覆盖图册 `CoverSite`）：**
   - 流本身是位置序列 `Pos = Fin T`。
   - 断句、换行、虚词共同动态生成一张**允许交叠（non-disjoint）**的 `CoverSite Patch Pos Val`：
     - **嵌套区域**（如 `indent`、`以`、反事实 `若…则`）：生成包含关系 `U_inner ⊂ U_outer`，并在运行时压入 `LinSection` 的 `RehearsalFrame`（享受 M1 容量界与 M2 `forkJoinLedger` 卫生律保护）；
     - **交叉/重叠区域**（如 `互文`、`兼语`、`跨句零回指`、`多断句对照`）：生成交叠片 `U₁ ∩ U₂ ≠ ∅`（共享特定 `Claim` 如施事槽、时地坐标或边界字位），无需强行归入同一父子树。
2. **纤维上的局部演化与 `ExactHorizon` 边界封装：**
   - 每张片 `k` 内部是一个局部 `Triple / Zi`（拥有内部状态 `S_k`、观察边界 `O_k = 面`、局部守卫 `G_k`）。
   - 当一张嵌套卡闭面回写外流时，通过 `horizon : S_k → O_k` 提交其`面`，且若该卡要成为外层可复用的独立黑盒节点，必须受 **P1 `ExactHorizon`（`FiberLift`）** 与 **P2 `PooledBudget`** 约束；否则只能作为带洞的 `S2` 草图（`CalibratedMingCondensation`）并保留 `LueGuard`。
3. **跨片 `CompatCocone` 粘合与有界歧义池（M4）：**
   - 相邻或交叉的局部片通过 `CoverSite` 的重叠一致判据（`CompatCocone.overlapAgree`）粘合。
   - 多断句或零回指带来的多候选覆盖进入受容量门控的 `AmbiguityPool`（M4）：若在当前语境下消歧收敛到唯一 `GlobalGlue` 且所有片满足 `ExactHorizon`，裁决为 `.allow`（`定`）；若多套合法覆盖并存或分支超容（`ambiguityOverflow`），强制失败关闭为 `.openLocus`（`缺`）；若出现闭环扭曲（`CoverTwistHolonomy`）或违反守卫，裁决为 `.reject`（`悖`）。

> **与 [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L67) 架构约束的兼容性 `[已证/仓库现有]`：**  
> `ONE-WEN.zh.md` §2 强调「前提语境（嵌套栈）、世界状态（相继提交）、观察窗（商映射）」在数据结构上应保持分离，不能强行揉成单一对象。上述 `Fibrational Chart-Stream` 恰好尊重了这一分离：`LinSection` 管嵌套前提栈（`M2/M3`），`Zi.step` 管相继世界状态提交，`horizon` 管商映射观察窗，`CoverSite` 管跨片非树粘合——各司其职，仅在「边界 `面`」处以 `FramedWeb` 的 P1–P3 接口咬合。

---

## 四、有损闭面何时掩盖内部矛盾（四类精确失效机制）

「闭面（Closing the boundary `面`）」的本质是**商投影（`horizon : S → O`）与局部截面打包**——为了防止一维流爆栈，必须丢弃内部细节。但仓库在 [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)、[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) 与 [`MacroUnit.lean`](../../../formal/Dao/Core/Structure/MacroUnit.lean) 中已经证明，以下**四类精确拓扑条件**会导致有损闭面悄悄掩盖致命内部矛盾：

### 机制 1：纤维分裂漏出（P1 失效：`FiberSplit` / `ExactHorizon` 破缺）`[已证/仓库现有]`

- **发生条件：** 闭面函数 `q : S → O` 把两个内部状态 `s₁, s₂` 压到了同一个表面读数 `q s₁ = q s₂ = b`，但两者在守卫、后继可达性或允许动作上分裂（`YunSplitAt` / `FiberSplit`）。
- **形式后果：**
  1. `yunSplitBreaksMacroZi`（及证人 `hiddenDrainSplitsYunWitness`）：一旦纤维分裂，宏观上**不存在任何只看 `面`（`Outer`）的健全证书**能合法放行 `b`；
  2. `FiniteLog.splitPassesBad`：任何只读 `面` 且不误报的警报，必将在暗含坏状态的那一条轨迹上保持沉默；
  3. `MacroUnit.steeredWebRefutesWithoutOffer` 与 `tornWebRefutesWithoutNext`：哪怕相邻转移似乎可拼，只要「允许哪些动作（`Offers`）」或「下一步落到哪个读数（`jointNext`）」依赖被遮蔽的内部维度，`MacroKernelExact` 立刻破产。
- **多尺度层间传播定理（[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) §2.1）：**
  - **下裂不可遮（`lowerFateSplitUnshieldable`）：** 若内层局部卡 `p₁` 已经撕裂了外层关心的命运谓词 `A`，无论外层再怎么加高一层粗粒化闭面 `p₂`（`compHorizon p₂ p₁`），分裂必穿透向上，**任何上层抽象都遮不住底层偷换**。
  - **层内闭而合层裂（`mesoSplitInducesMacroSplit`）：** 反过来，即使每一个局部子句/坐标卡内都 100% `StaticXiang` 闭合（各自内部严丝合缝），只要外层汇总闭面 `p₂` 把两个命运相反的中层读数 `b₁, b₂` 压进同一个宏观标签 `c`，仍然会在边界合并处凭空制造出新的宏观分裂！
  - **非对称屏蔽边界（`verticalShieldedVsLeakedSplitWitness`）：** 并非所有内部振荡都会炸毁外流——只要内部差异被严格限制在与外层迁移正交的通道内（满足宏观 `DynamicXiang`），上层闭面就可以合法吸收内部震荡；一旦出现交叉耦合泄漏（`leakedNext`），宏观闭面即刻撕裂。

### 机制 2：成对局部一致但全局环扭（P3 失效：`TwistHolonomy`）`[已证/仓库现有]`

- **发生条件：** 文本或论证分成多张局部卡 `p₀, p₁, p₂`（或长文中的多段引用），满足：
  - 每张卡内部各自成立（`LocalTriviality`）；
  - 任意两张相邻卡在交界处完全顺滑对齐（`PairwiseOverlapConsistent`）；
  - 但绕行一圈的复合传输 `HolonomyChain` 存在非平凡扭转（无不动点，如 `mobiusTwistHolonomy` 中的符号翻转 `Bool.not`）。
- **形式后果：** `twistHolonomyRefutesGlobalSection`、`mobiusTricycleLocallyValidNoGlobal` 与 `MacroUnit.twistedRingRefutesWithoutGlue` 证明：**全篇其实没有任何全局一致的解释（`¬ GlobalSection`、`ViableBasin = ∅`）**，且任何只把局部截面抹平汇总的上下文无关摘要（`FlatSectionPred`）都不可能满足 `StaticXiang`。
- **语言学对应 `[构造/推演]`：** 许多看似「句句皆通、段段相承」的诡辩、或是多句零回指中前段把「他」作甲、中段滑向乙、末段又偷接回甲的文本，逐句检查和两两过渡检查全绿，但用 `HolonomyChain` 绕闭环一走就暴露零不动点矛盾。**仅检相邻边界的闭面机制必然漏过此类全局扭曲。**

### 机制 3：隐性资源/义务赤字被局部边界吞没（P2 失效：`PooledBudget` 破缺）`[已证/仓库现有]`

- **发生条件：** 闭面只汇报「当下状态读数 `horizon s` 还在」，却不汇报支撑该卡继续运作的代谢余量与前提债务（`PooledBudget` 违背，`draw > supply`）。
- **形式后果：** `ziDiscreteUnfedExhausts`、`pillarTwoDrainDefeatsMacroZi` 与 `MacroUnit.leakWebRefutesWithoutBudget` 证明：哪怕 `ExactHorizon`（P1）与 `LocalStepsGlue`（P3）双双成立，系统表面完全对齐，也会在有限步内必然耗竭归零崩溃；而 `exchangeAtlasPrunes` 更展示了：**当单子域出现局部赤字时，只有经全局图册把允许越界的破坏性动作剪枝掉，宏观 `gluedZi` 才能保住活性。**
- **语言学对应 `[构造/推演]`：** 在推演中省略「此推论以某种有限前提/稀缺资源为消耗代价」的闭面封装（如不传递 `S2` `LueGuard` 或消耗账本），会使外层误以为该结论可无限次安全复用（对照 [`AGENTS.md`](../../../AGENTS.md) 中的「一季的鱼捕完了」问题）。

### 机制 4：反事实/作用域污染的「边界洗白」（M2 / M3 失效边界）`[已证/仓库现有]`

- **发生条件：** 在假设域（`若…`、`enterRehearsal`）或临时视角域（`以…`、`enterTemporaryLens`）内使用了未经证实的传闻（`闻` / `.uStratum`）、价值立向（`愿` / `.s3`）或跨视域失效的经验守卫，而在「闭面」回写主干时，直接丢弃了内部来源标签与守卫状态，仅返回一个干净的命题结果。
- **形式后果：** 正是针对这一漏洞，[`ScaleUnit.lean`](../../../formal/Dao/Core/Structure/CoupledWeb.lean) 在 M2 与 M3 中用 `linRollbackPreservesViabilityAndForkHygiene` 和 `linTemporaryLensVsPermanentShift` 设立了硬性防火墙：**假设卡退栈时必须执行 `forkJoinLedger` 单调并入（禁止把 `闻/愿` 洗回 `理`）**，且若发生了实质性 `移境`（`shiftWorldHorizon`），必须将旧视域守卫永久标为失效（`intact = false`），从而在 `CalibratedMingCondensation` 跨境时触发 `lueGuardShiftReopensQue`，强迫重开 `openLocus`（`缺`）而不是假装闭面无损。

---

## 五、本报告结论摘要（供对抗审阅与综合使用）

1. **「开卡—算内—闭面」的最小精确模型（`[构造/推演]`）：**  
   既不是纯粹的 LIFO 定界延续（处理不了交叉覆盖），也不是纯粹的树状 Operad（处理不了共享纤维与互文），而是 **「`LinSection` 嵌套帧栈（管可回退/临时透镜与容量界） + `CoverSite` 交叠图册（管跨句零回指、互文与多断句粘合） + `FramedWeb` P1–P3 边界协议（管何时能无损商压为宏观 `Zi`）」**。
2. **闭面何时合法 vs 何时隐藏矛盾（`[已证/仓库现有]`）：**  
   闭面合法且无损的充要条件，恰好对应 `MacroUnit.webMacroKernelExact` 的三柱：**P1 `ExactHorizon`**（无动作与状态的 `FiberSplit`）、**P2 `PooledBudget`**（无隐性赤字）、**P3 `LocalStepsGlue`**（无 `TwistHolonomy` 环扭），外加跨壁栈帧卫生律（M2/M3）。缺任意一柱，仓库已有对应的有限零公理反例证人（`steeredWeb` / `tornWeb` / `leakWeb` / `twistedRingWeb`）证明表面一致必掩盖真实裂隙。
3. **待实证检验的开放边界（`[反例/未定]`）：**  
   如何在 1D 串行流**在线**扫描过程中，以可控复杂度动态维护 `CoverSite` 的交叠片集（何时合并相邻片、何时因后续字流触发 `ambiguityOverflow` 并回退重切），尚未在 `formal/Dao/Core/` 中形式化为带位置索引的流式算法，留待后续设计与实语料检验。
