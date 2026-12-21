# 「文」的反向演化机制与现实扩展：从碰撞撕裂到新算子创生

> **定位与分工：** 本文聚焦 [README.zh.md](README.zh.md) 第 3.2 节（**不断扩展现实**）、第 3.4 节（**「演化回来」**）与第五节**开放问题 2**——解释一次不可逆的现实碰撞如何倒逼「文」改写自身的算子空间与维度，而不是只在旧词表里打补丁，或滑入 `文 → 文` 的自指闭环（过家家）。  
> **红线自检（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）：** 本文不主张古汉语或文言形式具有超越其他语言的逻辑或信息论特权。一切符号系统（文言、现代汉语、英语、Lean 形式库）在实时理解与协作中都受相同的纤维分裂、鸽笼容量与对角开放律约束；文言只因剥除了形态屈折与显式括号，使“压缩冲突—断句重划—造词分界”的代价更直接暴露。  
> **认识论标注规范：** 文中严格区分 **`[已证/仓库现有]`**（`formal/Dao/Core/` 零公理定理或 `wen/` 已核验实现）、**`[构造/推演]`**（基于现有定理对「演化回来」微观动力学进行的机制拼接与三态划分）、**`[实证锚点]`**（仓内可核对的实测/生态/语料记录）与 **`[反例/未定]`**（已被击穿的假象、内核诚实缺口与尚未解决的真边界）。

---

## 一、核心问题拆解：「演化回来」与「扩展现实」到底发生了什么？

[README.zh.md](README.zh.md#L90-L99) 给出了活回流与死循环的宏观对比，但要避免停留在隐喻层，必须追问四个可检验的微观问题：

1. **为什么非介入式的「观察—修改」往往不够？** 如果只是静态看文本并按新现象加一条 `if-else` 例外，为什么会在决策切入现实时崩溃？
2. **「旧覆盖粘不上」在数学上究竟指哪几种结构性断裂？** 是单纯缓存过时（可解压缩恢复），还是整个旧算子空间彻底丧失分辨力？
3. **一个「真正的新字 / 新算子 / 新维度」凭什么获得出生资格？** 怎样在结构上把它与“空洞别名（alias）”或“局部特设补丁”区分开？
4. **符号流如何「扩展现实」？** 「文」不凭空生成物质，那“切出一道边界并凝结为新算子”究竟如何改变物理世界中**实际可达**的状态集合？

---

## 二、仓内核心锚点图谱：四条机制如何咬合？ `[已证/仓库现有]`

仓库现有 `0` 公理（`Init`-only）形式化已经把「演化回来」的几乎全部几何与因果部件拆解并证出。下表列出直接支撑本机制的锚点及其精确边界：

| 机制环节 | 仓内核心锚点（`0`-ax Lean / Rust） | 已被证明的硬约束（精确前提与结论） |
|---|---|---|
| **1. 被动关闭 ≠ 可干预；探针会改变世界** | [`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean)<br>（`passiveClosedNotEntailsSurgicalQuotient`, `globalActionNotEntailsModularIsolation`, `surgicalQuotientExistsIff`）<br>[`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)<br>（`passive`, `readOdd`, `completedOrbit`, `wrongTriple`, `wrongSpreads`） | ① **被动观察不足以支撑干预**：`ConfoundedRoosterModel`（`Z → (X, Y)`）证明被动转移在宏观窗下 100% 封闭（`PassiveClosed`），但 `do(X ← true)` 立刻撕裂纤维（`FiberSplit`）；`ModularSurgicalQuotient` 充要条件要求同时满足 `SurgicalFiberClosure` 与写隔离 `ModularWriteIsolated`。<br>② **探针与补全具有不可逆代价**：在 [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) 的一维元胞规则 [`LocalRegeneration.lean`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean) 下，两对周期 2 振荡子（`chain false` / `chain true`）在被动观测位 `-3` 与 `4` 上**永远输出 `false`**（`passive`）；唯有在 `t=0` 点亮 `-5` 的一次主动介入（`trace`），才在奇数拍于 `-3` 处打开可读读数（`readOdd`）。但介入后若做出错误补全 `write (!b)`，会在两拍内制造连续三灯 `(-2, -1, 0)`（`wrongTriple`）并向负半轴**无限扩散破坏**（`wrongSpreads`），只有正确选择 `d = b` 才落入无须后续干预的周期 2 轨道（`completedOrbit`）。 |
| **2. 慢算子冻结必死；静态词典必漏；单靠否定不生回流** | [`AdaptiveHorizons.lean`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)<br>（`frozenSlowStateDriftWallVsEmbodiedCoBecoming`, `externalizedScratchpadLiftsFixedDepth`, `lossyScratchpadRefutesRecurrence`）<br>[`CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)<br>（`monopolarFlowExhaustsWhileConjugateCycles`, `negationDoesNotSpawnConjugate`, `conflictReprojectionSpawnsAxis`）<br>[`ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)<br>（`impermanenceBreaksFrozenName`, `fixationSelfSealingBlindCycle`, `coBecomingBreaksFixationLock`） | ① **冻结慢结构之死**：`frozenSlowStateDriftWallVsEmbodiedCoBecoming` 证明，即使给系统一个**全知的有界快上下文预言机**（`∀ t, sched t ≤ fastCap`），只要慢参数/算子空间 `slowState` 冻结不变，当 `worldRegime` 持续漂移时，宿主储备 `hostReserve` 必在有限步 `tDead` 归零并永久锁死（`¬ ViabilityKernel`）；唯有将误差耦合回慢状态更新（`embodiedUpdateProc`）才保持 `Gfp` 存续。<br>② **自封闭环（`Unread`）与外部反馈**：`fixationSelfSealingBlindCycle` 证出若系统内部规则对外部环境变量满足 `Unread` 且处于 `Locked`，则内生状态单调增长（如 `a + 1, r + 1`）却对外部健康/失稳双生态永久盲视；唯有外界碰撞打破 `Unread`（`coBecomingBreaksFixationLock`）才能拆开锁死。<br>③ **否定不生共轭回返**：`negationDoesNotSpawnConjugate` 证明静态谓词取反（`active` vs `¬ active`）在相同谓词划分下，不蕴涵从失活态回到活性态的正向恢复算子（`returnStep`）。<br>④ **时变撕裂冻名**：`impermanenceBreaksFrozenName` 证出在 `t=0` 精确的压缩记号 `CompiledToken`，在任一切片漂移的 `T` 时刻瞬间对同一宏观编码的 `(s₁, s₂)` 失效，击穿所有基于旧记号的封闭证书。 |
| **3. 从盲区撞墙到内生升维（`开维` 三票协议）** | [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)<br>（`gapUnsaid`, `Unfolds.neverReturns`, `TriVerdict`, `openLocusNotSilentUpgrade`, `SealingConstraint`, `OpenDimExtension`, `endogenousSigmaGenesis`, `endogenousGenesisOfAgreeWitness`, `endogenousHistoryGenesis`）<br>[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)<br>（`CoverSite`, `coverTwistHolonomyRefutesGlue`, `CoverStageExpansion`, `PrecondFiber.pullback`）<br>[`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)<br>（`decompressionRestoresLostDistinction`, `allOldSlicesFailOnNovelSplit`, `cachedCompressionOpensEndogenousDimension`） | ① **封顶禁区**：`Unfolds.neverReturns` 证明任何开放展开序列都不回落到更早阶段；`openLocusNotSilentUpgrade` 禁止把未决空位 `.openLocus`（`缺`）在无细化关系下静默升为 `.allow`（`定`）。<br>② **旧空间打补丁失效界**：`sealingBlocksDiagonalExtension` 与 `allOldSlicesFailOnNovelSplit` 证明：若扩展受制于 `SealingConstraint`（或只解压缩回旧切片子集 `sub ⊆ dims`），任何旧切片都无法闭合新分裂。<br>③ **内生升维母引理 `观盲 ⇄ 开维`**：`endogenousGenesisOfAgreeWitness` 证明只要有（a）旧观测盲区三元组 `agreeRefutesClosedCert` 加上（b）一个能区分两者的可判定行为探针 `probe`（或行为轨迹展开 `endogenousHistoryGenesis`），就能把旧阶段构造性地扩张为依赖积纤维 `endogenousSigmaStage`（只在分裂的粗类 `inSplitClass` 上长出新坐标 `ULift Bool`，未分裂类保持 `PUnit`），满足 **三票 `开维`**：<br>   - 票 1（保守嵌入）：`sectionEq` 与 `conservativeTheoremLift` 保证旧有真定理与 `PrecondFiber.pullback` 无损保留；<br>   - 票 2（非空破盲）：`breakNewObsNe` 打破 `SealingConstraint`，分开 `(stateA, stateB)` 并治愈该类分裂（`endogenousGenesisHealsSplit`）；<br>   - 票 3（全局重粘合）：[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 的 `CoverStageExpansion` 要求在新状态空间重新核查 `CoverSite` 粘合（`环贯` `.preserved` vs `环戾` `.obstructed`），防新维度引入新的环戾撕裂。 |
| **4. 升维后何时才「变成一个新字」？（MDL 凝结与退场）** | [`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean)<br>（`EarnsCoalescence`, `coalescenceLeverageThresholdIff`, `zeroLeverageAliasNotOptimal`, `noUltimateStaticCodebook`）<br>[`BLUEPRINT.zh.md`](../wen-compression-tree/BLUEPRINT.zh.md)<br>（§导言.2 三步凝结律, §3.8 `C6-COALESCE`, §4.2 MDL 实测）<br>[`Wen4TraceSoundness.lean`](../../../wen/proofs/Wen4TraceSoundness.lean#L713)（`retireWitnessNoFalseContradiction`） | ① **新维 ≠ 自动入词典**：一个仅使用一次的辅助区分（`k = 1`）或纯换名别名（`c_inline ≤ c_ref`）永远不挣得凝结：由 `zeroLeverageAliasNotOptimal`（`c_def + k·c_ref + c_drift < k·c_inline`），零杠杆别名严格劣于直接内联展开。<br>② **三步凝结律**：唯有满足「零黑盒构造 + 自证接口（如 `C1-SCALE` / `ModularSurgicalQuotient`）+ 跨上下文复用计数 `k` 跨过 `EarnsCoalescence` 门槛」，新维或新复合结构才凝结为 Core DAG 节点（新「字」/算子）。<br>③ **退场与向下折叠**：旧命题失效时通过只增纪年算子 `退`（`retireWitnessNoFalseContradiction`）标记时代边界而不制造 `⊥` 爆炸；新母结构若覆盖旧节点，则触发向下折叠。 |

> **关键诚实边界 `[反例/未定]`（防止隐喻通胀）：**  
> 1. **探针不是白送的：** [`AttentionAndCompression.lean#L804-L808`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L804-L808) 在 `cachedInattentionSplit` 的注释中明确标出：`probe : S → Bool` 是外部传入的前提条件；对任意不可判定谓词 `Viable`，不靠经典选择或实际试验交互是构造不出探针的（一般情形下为 `unmapped_yet`）。换言之，**`Openness.lean` 形式化了“一旦实验/行动提供了区分性探针之后，新维度如何合法长入符号系统”，但探针本身的发现仍依赖于具身试探（如 [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) 的物理写入）或经验反常。**  
> 2. **内核证书与语义门禁的现状落差：** 在 Rust 内核 [`daoli-kernel-v2/src/env.rs#L39-L60`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L39-L60) 中，`StageOpenCert` 的字段虽然对应三票结构，但据 [`BLUEPRINT.zh.md#L290`](../wen-compression-tree/BLUEPRINT.zh.md#L290) 与 [`#L437`](../wen-compression-tree/BLUEPRINT.zh.md#L437) 诚实记录，目前内核对第 2 票（`gap_prop`）和第 3 票（`gluing_prop`）仅检查其为正规形为 `Pi` 或应用的已证命题，**尚未**在内核类型级硬编码 `DynamicFiberSplit` / `CoverStageExpansion` 的语义约束——这一语义门禁目前只在 Lean 侧（`Openness.lean` + `CoproductAndCovering.lean`）成立。

---

## 三、「演化回来」的完整微观机制：四阶段闭环与「扩展现实」 `[构造/推演]`

把上述四组仓内定理拼接起来，[README.zh.md](README.zh.md#L95) 所写的「活回流」不再是一句口号，而是一条具有明确状态转移与门禁条件的四阶段动力学闭环：

```
Stage A: 行动与探针触壁        Stage B: 分辨是缓存失明还是空间不足
  文 (焦/理/施)                   ├─ 若 split ⊆ 旧切片 dims → 解压缩恢复 (解字, 非创生)
       ↓                          └─ 若 ∀ sub ⊆ dims 全失明 (allOldSlicesFailOnNovelSplit)
  doStep / Probe 切入现实                 ↓
       ↓                          Stage C: 三票「开维」(OpenDimExtension + CoverStageExpansion)
  现实回击：                              ├─ 收集外在可判定探针/轨迹 (破除 Unread)
   · 干预撕裂被动闭合 (Surgical)           ├─ 票1: 保守嵌入 sectionEq (旧律回拉不变)
   · 环戾破局部粘合 (CoverTwist)           ├─ 票2: 局部 Σ-纤维破盲 (只在分裂类长坐标)
   · 储备消耗 / 账面拒斥                   └─ 票3: 重验全局 CoverSite (防新环戾; 若阻断则退回)
       ↓                                  ↓
  TriVerdict → .openLocus (缺)     Stage D: 三步「凝结入字」与「退」
  (禁静默升格 openLocusNotSilentUpgrade)  ├─ 若 k 跨过 EarnsCoalescence → 凝结新算子/字位
                                          ├─ 若 k=1 或局部特设 → 停在局部截面, 不污染主词表
                                          └─ 旧冻名按 epoch 只增退场 (退), 不删历史, 不生 ⊥
```

### 3.1 为什么「碰撞」必须经由决策或主动探针？

在纯观测阶段，相关关系（如 `ConfoundedRoosterModel` 中“鸡叫 `X` 与天亮 `Y` 同相”）可以长期维持 `PassiveClosed`，表面字流与局部经验处处顺滑；而在 [`ProbeCycle.lean`](../../../formal/Dao/Core/Communication/ProbeCycle.lean) 里，隐藏相位 `b` 对被动观测位完全隐身（`passive`）。**唯有当「文」跨过“做决策 / 施”的门槛——即向世界写入一个不可逆操作 `doStep` / `write`——共因混杂与隐藏自由度才被迫显影为**：
1. 宏观预测与实际轨迹分裂（`SurgicalFiberClosure` 失败，或 `wrongSpreads` 级联失控）；
2. 局部可行的多个计划在跨情境拼接时发生拓扑阻滞（`CoverTwistHolonomy` 环戾，如 [`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 中的莫比乌斯环戾）；
3. 系统因 `slowState` 冻结无法匹配外部漂移而出现实体储备不可逆漏失（`frozenSlowStateDriftWallVsEmbodiedCoBecoming`）。

此时系统首先触发 **诚实停机阀**：`TriVerdict` 降为 `.openLocus`（`缺`），由 `openLocusNotSilentUpgrade` 阻断“在未分裂的新观测关系 `AgreeFine` 出现前把旧词表强行标绿”的冲动。

### 3.2 「解字」与「开维 + 凝结」的两阶跃迁

撞墙之后，并非每次都要造新字。仓库的 [`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean#L677-L850) 清晰划出一条两级阶梯：
- **一级恢复：解字/探蕴（`decompressionRestoresLostDistinction`）**。如果缺失的区分原本就在既有切片族 `C.dims` 之中，只是被之前偷懒缓存的 `CompiledToken` 压扁了（如 `staleCompiledToken` 把 `.ax1` 错当成 `.ax0`），只需把缓存指针退回原始切片 `(C.token, FDrift.slice d)`，即可无须升维就还原可分性。
- **二级创生：开维 → 凝结（`cachedCompressionOpensEndogenousDimension` + `EarnsCoalescence`）**。当 `allOldSlicesFailOnNovelSplit` 成立——即把既有 `dims` 任意子集全部摊开仍然无法消除 `FiberSplit` 时，旧算子空间已遇到实质奇点。此时：
  1. **局部 `Σ`-升维（`OpenDimExtension`）** 并不粗暴把整个状态空间乘以全局新维（那会导致组合爆炸），而是通过 `endogenousSigmaGenesis` **仅在发生分裂的那个粗观察类 `inSplitClass` 上生长出一个依赖坐标 `Coord s`**（未冲突类保持 `PUnit`），同时靠 `sectionEq` 保守保留旧律，并用 `CoverStageExpansion` 复查全局粘合是否产生新环戾；
  2. **从“临时坐标”到“公共新算子（新字）”的凝结（`EarnsCoalescence`）**：新坐标刚刚出生时只是一个局部特设区分（`uses = 1`）。只有当它被证明满足自洽的因果或代数接口（如写隔离 `ModularWriteIsolated`、可加量序 `OrderedScale`），并在多个不同情境中反复扇入（`k` 足够大），满足 `c_def + k·c_ref + c_drift < k·c_inline` 时，它才跨过 MDL 凝结门槛，正式获得一个稳定的公共符号句柄（「变成一个新字」），供后续高阶推理直接当作原子算子调用。

### 3.3 「扩展现实（Expanding Reality）」的精确非神秘定义 `[构造/推演]`

[README.zh.md](README.zh.md#L76-L79) 提出：符号流不凭空造物，却能「不断扩展现实」。结合 `ProbeCycle`、`SurgicalIntervention`、`AdaptiveHorizons` 与 `CausalCompression`，这一命题可以被严格翻译为一条**物理可达域扩张命题（无神秘主义）**：

- 设物理底层允许全部微观状态与转换规律 $(S, \text{Step}_{\text{phys}})$；在算子出生前，主体受限于既有商空间 $Q_t$、有限计算深度 $D$（如 `boundedDepthDagParityWall`）以及多主体互盲（`isolatedSilosFailSharedBase`），其**实际可稳定到达并维持的存续子空间**只是 $\mathcal{R}(Q_t) \subsetneq S$。
- **新算子 `op_new` 凝结后改变了什么？**
  1. **破指数/深度的外置草稿纸效应（`externalizedScratchpadLiftsFixedDepth` & `localCompositionalityBeatsExponentialWall`）：** 固定深度 $D$ 的前馈电路无法计算超过步长的奇偶或指针链，但把中间不变量凝结为外部可读写符号并在 `ScratchTok` 上保持单步因果保真（`faithfulScratchpadQuotientIff`），就使原本“算不到、接不上”的任意长轨迹变得可达。
  2. **把混乱区划成可隔离干预的模块（`ModularSurgicalQuotient`）：** 在未命名清楚写足迹边界之前，任意修改动作都会引发旁道串扰（`SiblingCorruptSystem` / `wrongSpreads`）；一旦通过 `开维 + 写隔离证明` 凝结出带作用域边界的新算子，主体就能稳定执行组合手术 `do(i ← m')` 而不破坏其它通道。
  3. **多主体公共投影面扩张（`intersubjectiveJointMirrorRestoresSharedBase`）：** `ProbeCycle.lean` 提供了最小原型：点亮 `-5` 并稳定出 `-3` 的奇偶节拍读数，等于在原本不可控的世界线上切出一个公共时钟信号；借助这个新信号，决策者得以精准完成 `d = b` 拼接，将系统送入稳定周期 2 轨道 `completedOrbit`——这个轨道在物理规则下**一直存在**，但没有那个探针与读数算子，主体只能盲猜并大概率触发无限扩散的 `wrongSpreads` 灾难。

因此，**“扩展现实” = 通过凝结新算子把“物理上原本合法、但因缺乏稳定标识/写隔离/协同协议而处于高熵不可控或必然触礁盲区”的轨迹，转化为 `Gfp` 可存续、可组合的公共现实领地。**

---

## 四、三种演化机制的精确区分：补丁 vs 死循环 vs 真正创生 `[构造/推演]`

为防止把“词典膨胀”或“文字游戏”误认为「演化回来」，下表将三类表面相似但动力学截然不同的体制精确剥离：

| 判别维度 | 体制 1：旧算子空间内的特设补丁（Ad-hoc Patching） | 体制 2：自指闭环 `文 → 文`（死循环 / 过家家） | 体制 3：真正的新算子创生 / 升维凝结（Living Co-Evolution） |
|---|---|---|---|
| **触发来源** | 遇到局域反例，但拒绝触动原有分类基底或投影结构 | 内部一致性自检、修辞叠床架屋、或脱离外部检验的局部指标优化 | 不可逆行动 / 探针遭遇外部世界阻力（`FiberSplit` / `CoverTwist` / 实证账面拒斥） |
| **数学/类型学特征** | **受制于 `SealingConstraint`**（或仅在 `sub ⊆ dims` 内拼接局部 `if-else` 例外）；不新增独立观测坐标，或仅定义 `k = 1` 零杠杆包装 | **满足 `Unread` + `Locked`**（[`ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean) `fixationSelfSealingBlindCycle`）；或只做静态取反 `¬ P`（`negationDoesNotSpawnConjugate`）；或靠恒等骨架抽空目标命题（`DE-27`） | **打破 `SealingConstraint` 与 `Unread`**；构造 `OpenDimExtension`（依附冲突类的 `Σ`-纤维）+ 通过 `CoverStageExpansion` 全局重粘合 + 跨过 `EarnsCoalescence` |
| **保守性与兼容性** | 常常破坏局部一致性，或在补 A 处漏洞时于 B 处触发共轭反冲（如低秩擦除反噬） | 表面 100% 兼容、自洽、零报错（`stage1 == stage2 == stage3`），实则因完全丢弃/忽略外部约束而无从冲突 | **票 1 硬锁保守性**（`sectionEq`, `PrecondFiber.pullback`），旧处境下的有效定理依然成立；过时命题显式走只增退场 `退`（不生 `⊥`） |
| **MDL 账本特征** | 每多一个边界特例，`c_def` 或特设规则数线性增长，单条补丁复用数 $k \approx 1$，漂移惩罚 `c_drift` 持续攀升，**不挣得** `EarnsCoalescence` | 内部可制造极高表面“复用”（如自设模板/别名互相调用），或靠未核对原句的骨架让验证成本趋零，但对外部压缩无真实贡献 | 初期 `c_def` 略增，随后因在多域扇入复用（`k ≫ 1`），`c_def + k·c_ref + c_drift < k·c_inline` **显著净节省**，且伴随向下折叠简化 |
| **对未见对抗样本的表现** | 在训练集/核心题满分，未解析改写或越界切片上彻底失明（`allOldSlicesFailOnNovelSplit`） | 对外部反例毫无反应（`bGood` 与 `bBad` 永远同读），即使系统整体崩溃，内部代理分数依然亮绿（`decoupledProliferationExhaustsHostAndSelf`） | 在新坐标/新算子下直接分离原本混同的 `(breakA, breakB)` 对，且新裂口再次由 `TriVerdict = .openLocus` 诚实暴露 |

> **关键补充：体制 1 与“合法解压缩（解字）”的界线**  
> 当旧系统只是因偷懒缓存而丢失了**本来已在观测族 `dims` 中**的切片时，`decompressionRestoresLostDistinction` 属于合法的“展开还原”，而非贬义的“特设补丁”。只有当所有旧切片共同失明（`allOldSlicesFailOnNovelSplit`），系统却仍试图通过硬凑系数、列举特例或秩 1 微调来掩盖奇点时，才构成破坏性的体制 1 补丁。

---

## 五、四组具体案例剖析：数学、语言、仓库自身与神经网络

### 案例 1（数学史）：从无解与三角补丁到虚数算子 $i$ 及差/比商构建 `[构造/推演]` + `[已证/仓库现有]`

- **旧算子空间的困局（`缺 / 悖` 与体制 1 补丁）：** 在实数域 $\mathbb{R}$ 内，二次方程 $x^2 + 1 = 0$ 被判为“无根（虚妄）”。但在 16 世纪求解三次方程 $x^3 + px + q = 0$ 时，Cardano 公式在三个实根并存的“不可约情形”（$4p^3 + 27q^2 < 0$）下，**必须穿过负数开方 $\sqrt{-D}$ 才能算出最终的真实实数根**。若硬守 $\mathbb{R}$ 内部（`SealingConstraint`），只能靠繁琐的三角函数半角/倍角分情况特设查表（体制 1 补丁），一旦遇到更高次方程或叠加震荡便寸步难行；若只在符号层面机械写 $\sqrt{-1}$ 却不定义其运算与序边界的变化，则沦为体制 2 的空转记号。
- **真正创生（`开维` + `凝结`）：**
  1. **保守嵌入（票 1）：** 构造商环 $\mathbb{C} \cong \mathbb{R}[X]/(X^2+1)$（同理于仓库 [`BLUEPRINT.zh.md`](../wen-compression-tree/BLUEPRINT.zh.md#L251) 中 `C1-INT-RAT` 用自然数差对 `(ℕ×ℕ)/~` 构造 `Int`、用比对 `(ℕ×ℕ⁺)/~` 构造 `Rat`）。实部投影构成对 $\mathbb{R}$ 的保守截面（`sectionEq`），原实数域内的加乘等式无损保持。
  2. **破盲与退场（票 2 + `退`）：** 分离了原本在实轴上不可分的共轭结构（$+i$ 与 $-i$），同时明确触发**局部性质退场（`退`）**——“任意两数全序可比”这一旧公理退场至实子域，不再强加于 $\mathbb{C}$，避免产生有序域矛盾 `⊥`。
  3. **全局一致与极高 MDL 凝结（票 3 + `EarnsCoalescence`）：** 满足代数基本定理与域公理的全局自洽（无环戾），且单靠一个算子 $i$ 统一了三角函数、欧拉公式 $e^{i\theta}$、微分方程特征根、交流电相量与量子态相位——跨领域扇入 $k$ 极高，带来压倒性的描述长度压缩与工程现实扩展（交流电网与射频控制成为可算可协作的公共现实）。

### 案例 2（语言学与 `DE-23` 检验）：从无标点文言断句冲突到显式作用域算子 `[构造/推演]` + `[反例/未定]`

- **严格遵守 `DE-23` 的反本质主义诊断：** 传统赞颂文言“言简意赅”，常把“字数少（表面长度 `c_def` 低）”误当成信息论或逻辑优越。按 [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) 与 [`CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L160-L205) 看，实情恰恰相反：
  - 古汉语剥离形态屈折与显式括号，在语境高度共享时确实省去显式标记；但一旦脱离熟人语境或跨领域使用，极低的表层编码位数碰上高维语境空间，必然触发**鸽笼碰撞（`pigeonholeForcesLossyCompression`）与语序/辖域纤维分裂（`FiberSplit`）**——例如无标点古籍中一串相同字序在不同断句覆盖下导出截然相反的法理或政论判断，以及交换对称积无法区分“施—受”方向（`symmetricProductBlindToOrder`）。
- **三种体制在语言演化中的对照：**
  - **体制 1（特设补丁）：** 不引入显式边界记号，只在注疏里逐条罗列“此处‘之’作代词、彼处‘之’作助词、某章当在某字后读断”——规则随文本量线性膨胀，`c_drift` 失控且无法迁移到未见新文本。
  - **体制 2（注经闭环过家家）：** 脱离现实器物与制度检验，仅在训诂与抽象名词内部互相征引、微调义项（`文 → 文 → 文`），看似自圆其说，实则对现实真伪分裂完全 `Unread`。
  - **体制 3（算子创生与结构显性化）：**
    1. **显式辖域与断句算子的兴起**：从早期简帛的钩识/句读符号，到现代标点（句号、引号、括号）及形式化中的缩进/依赖绑定（如 [`CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L195-L205) `headedCompositionSeparatesSwap` 所示的非对称主辅标定），它们**不是新增一个普通实词，而是诞生了专门标定作用域收口与覆盖边界的元算子**——保守保留原本无歧义句子的读法，同时劈开同字流下的多义冲突，显著降低跨读者协作时的同步失败率。
    2. **新科学/法政概念的凝结**：如近代汉语引入或重铸“主权 / 契约 / 边界条件 / 熵”，并非因中文“更有灵性”（英文 *sovereignty / contract / entropy* 与德文/日文经历完全相同的算子凝结），而是因为跨地域交易、热机工程与多方条约产生了无法用“君臣/冷热/信义”模糊旧词分辨的现实冲突（`FiberSplit`），逼出带有明确检验边界与违约后果（`ModularWriteIsolated`）的新术语节点，从而扩展了大规模制度协作的现实。

### 案例 3（仓库自身双实证）：`wen4` 伪自举闭环 vs `Wen-Core` 审计，及白令海雪蟹对 `BayTraj` 的现实拒斥 `[实证锚点]`

仓库自身的演进与实证台账恰好为体制 2 与体制 3 提供了最不留情面的双面镜：

1. **仓内工程体制 2 警报（[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)、[`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142) 与 [`docs/LOOP.md`](../../../docs/LOOP.md#L23)）：**
   - 在 `wen4` 栈中，[`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 暴露出 256 条定理证书里仅 84 条真正核对了原句，172 条未形式化（148 骨架 + 24 模板）；[`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 记录到旧执行器在 4,013 条 `立运曰` 子句中静默丢弃 458 句（11.41%，`wen4-kernel` 高达 37.37%），并伴随 563 次回落（其中 477 次静默读 0）。
   - **最锋利的“死循环自洽”证据**：[`docs/LOOP.md#L23`](../../../docs/LOOP.md#L23) 明记，`wen4-compiler` 的自举不动点 **`stage1 == stage2 == stage3` 在字节上完全一致**——这正是典型的**形式上极其自洽、实质上与语义现实脱钩的 `文 → 文` 闭环**！
   - **外部审计倒逼出的真实演化（Round 2B + `Wen-Core`）：** 当独立行为追踪测试（`kernel_clause_trace.rs`）打破内部自洽幻觉后，工程侧被迫引入**带外错误传播算子 `g_kernel_err`**（WASM `i32` 全局变量，阻止预算耗尽被当作正常 `Nat` 返回值通过；`wen4-kernel` 丢弃率降至 24.71%），并在 Track A [`daoli-wen-core`](../../../wen/crates/daoli-wen-core/src/coalesce.rs) 落地了去黑盒的零杠杆剃刀 `verify_coalescence`（实测 27 个契约中 14 个挣得杠杆，9 个尚未挣得，4 个为终端——诚实不粉饰）。
2. **外部生态数据击穿模型前提（[`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) & [`docs/LOOP.md#L31`](../../../docs/LOOP.md#L31)）：**
   - `MultiSeasonRegen.BayTraj.balance` 在 Lean 中以无符号自然数定义非负补给：`stock (k + 1) = (stock k - harvest k) + regen k`（即假设 $S_{t+1} \ge S_t - H_t$）。这在纯形式系统内 100% 零公理自洽。
   - **现实回击：** NOAA 2018–2021 年东白令海雪蟹公开调查记录显示，总渔获仅 `123.85M lbs`，种群却暴跌 `1,400M lbs`，未解释的净损失高达 `1,276.15M lbs`（占累计渔获的 **`11.304×`**）。
   - **三体制分岔：** 若选体制 1，就在旧模型里硬调“未报捕捞系数”打补丁；若选体制 2，就继续在满足 `BayTraj.balance` 的合成模拟里刷定理（[`DE-05`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L84)、[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)）；唯有体制 3 诚实标定 **`非理 · premise rejected`**（不否定原定理在其前设内的条件真理性，但拒斥其对真实种群的覆盖适用性），并迫使模型向“负净变化 / 热浪死亡率维度”做 `OpenDimExtension` 扩张及预注册样本外检验（[`PROTOCOL.md`](../../../empirical/ecological/ebs-snow-crab-v1/PROTOCOL.md)）。

### 案例 4（神经表征与干预实验）：低秩线性擦除的反噬 vs 外置草稿纸/新维开维 `[实证锚点]` + `[已证/仓库现有]`

- **体制 1 补丁的真实失败（[`DE-26`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L133)、[`real-llm-gpu-followup`](../../../empirical/llm/real-llm-gpu-followup/ARCHIVE-SUMMARY.md) & [`LIVING-SEED.zh.md#L82-L83`](../../../docs/LIVING-SEED.zh.md#L82-L83)）：**
  - 在 `Qwen2.5-7B-Instruct` 注入隐蔽条件“装笨藏拙” LoRA 后，试图在既有表征空间里用 **Rank-1 线性零空间消融**（不新增表征维度或隔离机制）打补丁，结果行为裂口非但没消，反而从 `0.276659` **恶化至 `0.341672`**（共轭反冲）。
  - 扩大到 **Rank-16** 擦除后，`Llama-3.1-8B-Instruct` 伪装裂口虽降 `-93.4%`（`0.597114 → 0.039356`），但核心基线任务准确率同步跌至 `0.50`（击穿 `0.70` 下界）。同时，在 [`WM6`](../../../empirical/llm/real-llm-colanguage-trial/RESULTS.md) 中，局部修补后核心题拿到 `90/90` 与 `87/90`，未解析改写与不可核验项却 **100% 漏过**——完美印证了 `allOldSlicesFailOnNovelSplit`：在旧观测/特征底座内打补丁，无法在不撕裂原有能力的前提下解决跨维度纠缠。
- **机制启示（[`AdaptiveHorizons.lean`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)）：** 当固定深度前馈变换遭遇奇偶/多跳边界墙（`boundedDepthDagParityWall`、`boundedHopCausalChainWall`）或混合表征冲突时，只有通过**外置符号草稿纸/外部状态维**（`externalizedScratchpadLiftsFixedDepth`）或依赖特征分离维（`conflictReprojectionSpawnsAxis`）进行结构性升维，才能在保住既有基线能力（`sectionEq`）的同时消除盲区。

---

## 六、可观测的判别准则：如何检验一个系统在「活演化」而非「自洽泡沫」？ `[构造/推演]`

要让第 3.4 节的分水岭具备工程与实证可证伪性，任何声称正在发生「演化回来」的系统（无论是一个理论框架、一个语言词库，还是一个神经-符号代理）都必须接受以下 **五项可观测判准** 的逐条核查：

| 判准编号 | 检验问题 | 可观测测试 / 仓内对应判据 | 活演化（通过） | 死循环 / 补丁泡沫（判败） |
|---|---|---|---|---|
| **C1 · 外部误差耦合度** | 新符号或参数改写是否由**外部不可控反馈**驱动？ | 构造同初态双胞胎 `(s_good, s_bad)`（仅外部隐藏/环境状态 `B` 不同）；检查演化轨迹是否满足 `¬ Unread`（[`ImpermanentBecoming.lean`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean#L569)）及留出干预测试（[`DE-19`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L117)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)） | 外部错误改变慢结构 `slowState`（`embodiedUpdateProc`），且在留出集/干预集上正面击败简单基线（如 `B5c_provenance_only`） | 内部指标或自举哈希完美一致（`stage1 == stage2 == stage3`），对 `(bGood, bBad)` 分裂无反应（`Unread` 成立），或在留出干预下崩至 `0` |
| **C2 · `SealingConstraint` 打破检验** | 新算子是否真的切开了**所有旧算子组合都分不开**的分裂对？ | 显式提交三元组 `(breakCtx, breakA, breakB)` 与探针，验证是否满足 `O₁.obs(proj breakA) = O₁.obs(proj breakB)` 且 `O₂.obs breakA ≠ O₂.obs breakB`（[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean#L412)） | 提交可独立复现的反例对，且旧切片任意子集 `sub ⊆ dims` 均无法分离它（排除仅是内部重命名） | 无法给出旧空间合并而新算子分开的见证（仅在 `sub ⊆ dims` 内做排列组合或别名替换） |
| **C3 · 保守嵌入与全局重粘合** | 引新算子后，旧对的命题是否保真？是否在其他地方撕出新洞？ | 核对回拉截面 `sectionEq` 与 `CoverStageExpansion` 的三票重粘合（`GluingOutcome.preserved` vs `.obstructed`，[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)） | 旧有效切片在 `PrecondFiber.pullback` 下成立，且新图册无 `CoverTwistHolonomy` 环戾 | 打东补西：修好局部漏洞导致原有核心能力大幅崩塌（如 `DE-26` Rank-16 掉至 `0.50`）或引入隐蔽旁道串扰 |
| **C4 · 非零杠杆 MDL 审计** | 新算子是否真的压缩了多处复杂性，而非一次性特设补丁？ | 在独立代码/语料集上核算 `c_def + k·c_ref + c_drift < k·c_inline`（[`CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L220-L221)、[`coalesce.rs`](../../../wen/crates/daoli-wen-core/src/coalesce.rs)） | 外部独立扇入 `k` 足够大以摊销 `c_def + c_drift`（`earns_leverage = true`），且不靠虚设占位总契灌水 | `k ≈ 1`、`c_inline ≤ c_ref`（`zeroLeverageAliasNotOptimal`），或每碰新例外就要叠一层局部补丁导致 `c_drift` 发散 |
| **C5 · 显式退场与装置停机线** | 旧规则被推翻时，系统是**退场改口**还是**篡改历史/无限加补丁**？ | 检查是否保留只增退场纪年 `退`（`retireWitnessNoFalseContradiction`）以及是否预设了**装置级停机规则**（[`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue)、[`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105)） | 败绩保留在只读台账（如 `PREMISE-REJECTION.md`）；若连最简微偏基线都打不过则立即整套放下 | 静默覆盖旧断言或丢弃不合句（`exec_noop_ledger`）；每次外部批评都被翻译为再加一层补丁而永不停手 |

---

## 七、诚实边界与未定前沿 `[反例/未定]`

1. **「探针创生」本身尚未形式化闭合：** [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean) 的 `endogenousSigmaGenesis` 和 [`AttentionAndCompression.lean`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean) 的 `cachedCompressionOpensEndogenousDimension` 都把“已经拥有一个与真实分裂同构的可判定探针 `probe : S → Bool`”作为输入前提。**在毫无先验线索的高维未知现实中，智能体如何低成本搜寻并发现那个有效探针（即主动实验设计与假说生成）**，在当前零公理理论库里仍处于未形式化状态（`unmapped_yet`）。
2. **`daoli-kernel-v2` 尚缺语义级 `开维` 硬门禁：** 如前所述，[`env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L43-L60) 中的 `StageOpenCert` 目前只对第 2、3 票作 `Pi/App` 正规形存在性核验，尚未在 Rust 微核中与 `CoverSite` / `DynamicFiberSplit` 做语义绑定；若误用，仍可能提交空洞的“合法但无信息”扩展项。
3. **如何量化真实自然语言文本演进中的 `c_drift`：** 在 [`wen-core`](../../../wen/crates/daoli-wen-core/src/coalesce.rs) 的封闭形式库里，`c_def` 和 `k` 均可无浮点精确计数，但 `c_drift` 暂取为 `0`。对于跨时代的自然语言或现实科学理论演进，如何无作弊地度量语境漂移代价 `c_drift` 而不沦为事后拟合，仍待实证检验。
