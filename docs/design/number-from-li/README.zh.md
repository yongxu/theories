# 从「理」中长出「数」：成一、失灵、破一升维与带界之量

> **状态：** 第一阶（Round 1：Route A `NumberGenesis`/`ScaleObstructions` + Route B `UnitFormation`）已获 Astra 6.3 终审签收 **`SIGN-OFF (P0=0, P1=0)`**（`10/10 PASS`，会话 `01a28b80-2f1f-7200-9522-8d347d6e0113`）；第二阶（Round 2：`ZeroBoundary` → `StockInitiality` → `NumberArithmetic` → `ModalFixpoint` → `CounterMachine`）已获 Astra 6.3 终审签收 **`SIGN-OFF (P0=0, P1=0, 10/10 PASS)`**（会话 `01a28bbc-77fd-7bb1-8014-c98cc3314d65`），并已完成 `Dao.Test.Axioms`（3,476 jobs，24,414 常量，33 个 `strictZeroModules` 全过）与 `core-isolated`（88/88 jobs）端到端构建核验；第三阶完善轮（Phase 3 / Route 2 精化：`ComplexAlgebra` + 无坐标 `QuadStock` 版 `ComplexGenesis`，见 [§3.6](#phase3-modules)）与 Alignment 相位/手性失明桥（[`PhaseAlignmentWalls.lean`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean)，见 [§六](#alignment-blindness)）均已通过独立只读审阅 **`Perfection Lean review SIGN-OFF (P0=0, P1=0, 6/6 Lean PASS)`**（严格 `#[]`：`403` + `305` + `108` 总常量，零 `.injEq` 豁免），并与 Route 3 + [`ComplexGenesisBridge.lean`](../../../formal/Dao/Analysis/Geometry/ComplexGenesisBridge.lean)（[`QUANTUM-AND-RECONTACT.zh.md#complex-from-composition`](../QUANTUM-AND-RECONTACT.zh.md#complex-from-composition)）完成联合注册与校验  
> **范围：** 统一第一阶 Route A（`Dao.Core.NumberGenesis`、`Dao.Core.ScaleObstructions`），Route B（`Dao.Alignment.UnitFormation`），第二阶五模块（`Dao.Core.ZeroBoundary`、`Dao.Core.StockInitiality`、`Dao.Core.NumberArithmetic`、`Dao.Core.ModalFixpoint`、`Dao.Core.CounterMachine`），第三阶「从理生复数」两模块（`Dao.Core.Number.ComplexAlgebra`、`Dao.Core.Number.ComplexGenesis`），以及对齐相位/手性失明桥（`Dao.Alignment.Theory.PhaseAlignmentWalls`）的架构总纲  
> **关联入口：** [项目总纲](../../../AGENTS.md) · [立向](../../../THEWAY.md) · [设计索引](../README.md) · [原问审计](../../ORIGINAL-QUESTIONS-AUDIT.zh.md) · [对齐诚实账本](../../LOOP.md) · [红牌登记簿](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)  
> **前置审计记录：** 第一阶开工前审计 session `01a28b60-4e7a-7c43-adb3-9d04bb7ca377`（第一阶终审裁决见 [§7.1–7.4](#audit-log)；第二阶预审 session `01a28ba2-1ae7-7c63-b45e-3abff2ec36db`，第二阶终审记录见 [§7.5–7.6](#round2-audit)）

> [!WARNING]
> **认识论与 `DE-30` 诚实边界声明：** 本文不宣称我们已经从纯物理虚无中推出了人类或生命心智里的「数概念」，也不把 Lawvere 初对象（`InitialUnfolding`）当作数的物理起源，更不把任何有限模型清单夸大为完备理论。文中严格区分四类命题：**已证 `#[]`**（零公理、零 `propext` / `Classical.choice` / `Quot.sound` / `funext` 的 Lean 推导）、**构造性模型见证**（特定载体上的分离与反例）、**不可避 `Q2` 原初前提**（系统内部不再展开的底元或结构输入）与**开放实证 / 学习问题**（尤其 `Q14`：没有预喂读法的主体怎样真正学会成一与改法）。

---

## 一、核心原问

把所有术语先放下，这一条研究线只追问三句相连的话：

1. **一个世界，怎样长出了可以被算作「一」的东西？**  
   世界里本来没有贴好编号的砖块，也没有写着 `Nat` 的标签。每一片叶子、每一条记录、每一次行动、每一份承当，彼此都有差异。凭什么在某种处境里，它们可以被当成「同样的一份」？
2. **一种区别在什么操作与问题下可以暂时忘掉、由此形成可计数的单位？**  
   「忘掉区别」不是糊涂，而是**商结构（quotient）**：只有当手头允许的操作（添加、取回、合并、切换）和眼下关切的问题（空不空、奇偶、是否越界、能否存活）都不再因为那项区别而给出不同后果时，同份（`SameUnit`）才站得住脚。换一套操作，同一批东西就会塌成完全不同的商。
3. **当后来新的相互作用使这个区别重新重要时，我们还有没有能力、时间和代价空间把它找回来？**  
   把异质的东西压成一个数之后，世界并不停止变化。共享的源头可能暴露，隐蔽的阶段转换可能发生，承受后果的各方可能分道扬镳。到那一刻，即使那个旧数字算得百分之百准确，它也已经装不下决定生死的差别。即使花代价去探测，我们也必须诚实区分三种结局：**重新辨清并还来得及救回**、**辨清却已无可挽回**、以及**探测这一步本身就跌破了不可逆底线**。

这三问直接承接 [总纲「我们用 Lean 追问生成的原理」](../../../AGENTS.md#generation) 的核心警觉：**同一个前提，在一处是恰当的起点，在另一处恰好是最值得解释的事。** 我们尤其要防备「过家家」——先替系统写好 `Nat`、标签或 `SameUnit`，再证明它能准确数数，然后以为自己解释了数的来历。

---

## 二、四环节与多分支主轴（否定「单线五阶梯」）

常见的教科书叙事喜欢把数讲成一条干净的升级梯子：`自然数 → 整数 → 有理数 → 实数 → 复数`。从「理」的视角看，**这种「单线五阶梯」是错的**：它把不同操作需求长出来的分支强行排成一条进步直线；不同扩展可能引入额外前提，哪些区别得以保留、哪些会在聚合时丢失，需要分别证明（例如 `Nat → Int` 本身是单射，丢失信息的是过程到净余额的折叠）。

本架构改用**四个环节 × 多分支主轴**来组织：

```mermaid
flowchart LR
  U["成一 (Unitization)<br/>忘掉当前无关差异"] --> E["同异 (Equivalence & Separation)<br/>操作律与观察窗决定的商"]
  E --> C["合成 (Composition)<br/>并合 / 迭代 / 复合 / 抵消"]
  C --> X["扩展与代价 (Extension & Sacrifice)<br/>得到新操作，丢掉旧不变式"]

  E --> B1["计数分支<br/>加 + 取回 + 空判"]
  E --> B2["截断/饱和分支<br/>无取回 / 有上限"]
  E --> B3["群阶/对称分支<br/>模 n 循环 / 不可换群"]
  C --> B4["位置与维数分支<br/>树形/正交结构 (≠ 标量)"]
  C --> B5["共源与聚合分支<br/>去重破坏加法；同数可异存"]
  C --> B6["博弈值与偏好分支<br/>序不决加，三比较可破加总"]
  X --> R["失灵与破一升维<br/>Regime Shift / 探测 / 带界之量"]
```

### 2.1 为什么其他「数」不是自然数的单线升级？

| 分支 | 它依赖的额外关系/操作 | 为什么不是自然数的单线升级 | 仓内对应锚点 |
|---|---|---|---|
| **位置 / 维数** | 分叉结构、正交轴、先后次序 | 贴步数标签（`s, t` 配时间索引）不改变盲策略的投影轨迹；树形库存的左/右分支差异不是长度加一 | `Stock Tag`；[`Unfolding.projectedTraceIff`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L232) |
| **群阶 / 对称** | 可逆操作、复合律、有限阶 | 群结构不必交换，也不必带非负序；一旦存在**幂等元**，Grothendieck 稳定化将该幂等元本身压至零（`idempotentCollapsesToZeroInGroth`）；**吸收顶元**则是将**整个尺度**压至单位元 `G.one` 的一条**充分条件**（`absorbingCollapsesAllGroth` / `groupHomCollapsesAbsorbingToOne`，非唯一可能原因） | [`GroupStruct`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L70)、[`boolXorGroup`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L335) |
| **概率 / 测度** | 独立合并、可加归一、细分尺度 | 仓内已证的共源反例聚焦于**去重合并与单源中断生存**（非一般概率测度公理化）：共源去重合并破坏 `merge x (add i y) ~ add i (merge x y)`，共源双件计数相同却在单源中断下生存相反；二进芝诺半步（`num / 2^exp → num / 2^(exp+1)`）永不归零 | [`03_c3_compression_and_iso.wenz` `zeno_half`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L161-L196)、[`ScaleUnit.zenoDyadicDrawInfiniteRunWitness`](../../../formal/Dao/Core/Structure/ZiOperator.lean) |
| **博弈值 / 偏好** | 多主体让步轮次、跨方案权衡、可比预序 | 序（`不逾`）不决定加法（`量不依序`）；三组严格比较就能推翻分项加总；逐步让步轮次衡量的是协议进度，不是内在效用 | [`scaleAddNotDeterminedByOrderWitness`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L708)、[`Agreement.lean`](../../../history/explorations/direction-review-20261216/commensurability/Agreement.lean)、[`Trade.lean`](../../../history/explorations/direction-review-20261216/commensurability/Trade.lean) |

此外，在「扩展与代价」环节，**净余额扩展（`Nat → Int`）是单射的，但过程→净余额的折叠是有损的**：知道终点余额从 `1` 到 `1`（净变动 `0`），看不出途中是不是已经跌破 `floor = 1` 触发了不可逆损失。

### 2.2 必须严格分开的三层（`Q14`）

| 层次 | 问的是什么 | 本轮三模块覆盖到哪里 |
|---|---|---|
| **1. 逻辑表征层** | 在已有类型论和 Lean 语义里，怎么把自然数、有序量、整数、区间、带界标量无循环、零公理地写下来？ | **已覆盖**（并对齐《文》原生语料现状与 [Q2 定义图审计](../nature-of-wen/46-q2-native-def-graph-audit.zh.md)） |
| **2. 关系涌现层** | 不预喂 `Nat` 与 `SameUnit`，仅凭局部操作律、观察窗与可达关系，**何时必然长出**等价计数商、何时必然坍缩、何时必须破一升维？ | **核心主链已证，边界清晰分列**：第一阶由 `LocalOpLaws` 推出 `SameUnit` 与取回（另需 `cEmpty`/`hObs` 得空/非空分离）；第二阶新增**无 `empty` 签名下的零之生成**（`ZeroBoundary`）、**无外部初对象的异质树直接 `SetoidInitial` 与规范代表 `CanonicalStock` 严格重建**（`StockInitiality`）、**任意初对象上的零-`Nat` 完整算术**（`NumberArithmetic`）、**正模态 μ-演算与构造性对偶边界**（`ModalFixpoint`）以及**有限控制计数器机与三条诚实程序边界**（`CounterMachine`）。一般物理系统如何自发取得稳定可消去耗取，仍属开放问题 |
| **3. 生命与智能习得层（`Q14`）** | 一个原本没有「一」的概念、也没有被外部硬编码读法/停止位/神谕键的主体，怎样在真实经历与代价约束中**自己学会**建立单位、发现旧单位失灵、并决定值不值得改法？ | **仍属开放问题**（本轮给出必须击败的竞争机制与反事实干预墙，绝不拿层 2 的存在性冒充层 3 的习得证明；参见 [`ORIGINAL-QUESTIONS-AUDIT.zh.md` Q14](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L131-L134)） |

---

## 三、三模块定理全景与诚实边界

> [!NOTE]
> **历史快照说明（Round 1，2026-12-19）：** 以下 §3.1–3.4 记录第一阶三模块在提交集成前的审阅快照（现已全部合入本地 `main`，且 `wen/wen-native/*.wenz` 与 `wen/atlas/*` 均未由本线改动）；第二阶五模块与当前 `main` 集成状态见 [§3.5](#phase2-modules)。

### 3.1 总览表：严格分列四类认识状态

| 模块 | **已证 `#[]`（核心无公理推导）** | **构造性模型见证（有限/局部反例）** | **不可避 `Q2` 原初前提** | **开放实证 / 学习问题** |
|---|---|---|---|---|
| [`Dao.Core.NumberGenesis`](../../../formal/Dao/Core/Number/NumberGenesis.lean)<br>（1860 行） | 零 `List`/`Nat`/`Fin` 共归纳行为商 `BehEq`；`LocalOpLaws` 推出 `SameUnit` 与取回（**不独自推出空/非空分离**）；配合 `cEmpty`/`hObs` 得 `EmptySeparated`；给定 `InitialUnfolding` 得精确表征与 `iterAdd` 典型代表上的合并加法；操作切换商二分 | 异构分叉树 `Stock Tag`（3 种 `stockSplit` 规则）；左支空判问法破坏 `SameUnit`；无 `remove` 时的二态 / `ℤ/2ℤ` / `{0,1,≥2}` 坍缩及恢复 `remove` 复原计数；`sharedSourceBreaksMergeAdditivity` 破坏合并加法 | `UnitSystem` 显式给定的空态 `empty`、操作签名与 `seedTag`；可观察空判（`cEmpty`, `hObs`）；表征定理所需的 `InitialUnfolding`；`Lfp` 作为元层归纳原理 | 物理世界里谁挑选了「同一次外部操作」与 `ask` 族？仅由操作律直接构造完整 `InitialUnfolding` 及无预喂主体的习得（`Q14`） |
| [`Dao.Core.ScaleObstructions`](../../../formal/Dao/Core/Number/ScaleObstructions.lean)<br>（1146 行） | 局部非重复轨道 `nonZeroNonnegCancelOrbitNoRepeat`（无需 `Interchange`）；有限有序量坍缩 `finiteCancellativeOrderedScaleTrivial`；序消去 vs 等式消去分离；Grothendieck 稳定化与非交换 `GroupStruct` 同态坍缩 `groupHomCollapsesGrothEq`；带全前提 `calibratedTradeLinearIff`；零消去三比较证伪 `threeComparisonsRefuteAdditiveScale` | 3 个真正前提锐度见证（`lv3SatScale` / `boolXorGroup`+`Eq` / `boolXorGroup`+`True`）；三类信息损失分离（代数群化 / `1→0→1` vs `1→2→1` 净余额 / 共源求和）；`trivialPreorderNeedsSecond`；`synergyScore`；`pseudoCommensurabilityDeletionIndistinguishable`；`integerWalletOrderVsExactPriceGap` | `calibratedTradeLinearIff` 假设可重复计数单位 `Nat × Nat`、全局背景不变性与精确整数平手 `(p,0) ~ (0,q)`；预序本身不是反对称全序 | 现实机构/生态里跨维度权衡何时真满足背景不变性？无理比率、有限噪声样本与非平稳成本表下如何做样本外检验？ |
| [`Dao.Alignment.UnitFormation`](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)<br>（1821 行） | 贴步数投影不变性（经 `Unfolding.projectedTraceIff`）；同一状态/转移骨架上的 Phase 1–4（Phase 1→2 为**外部扩大容许域**；Phase 3 为**一条充分的选定恢复协议**）；四护卫 `GuardedScalar`（一般定理为逐纤维共同动作+给定选择器保活，有限菜单存在性见 `guardedScalarFiniteMenuPolicy`）、`phase1ScalarSysGuarded` 与 **§4 投影级 `Stock` 汇合桥** `stockUnifiedConvergenceBridge` | 4 竞争机制未扰动一致 + 4 反事实干预分离；Phase 4「辨清却已无可挽回」与「探测本身跌破底线」；`GuardedScalar` **4 向逻辑独立性**反例（逐一证明其余 3 项成立）；非空转 `独 ⊭` `unitizationWeightNotEntailed`（`bearerA` vs `bearerB`）；§4 无标签树形不等 `¬ sameUnlabeledShape` 却 `BehEq` | `probe` 的物理成本、观测窗 `obs`、容许域扩张与承受者划分 `bearerA`/`bearerB` 由建模者显式写定；付款/观察/控制三角色在单一主体内合并 | 真实多 LLM/人类协作中，承受者如何拥有可见且可执行的否决权（`Q5`/`Q11`）？系统如何内生发现需要新增的探测轴与可到达的域漂移（`Q14`）？ |

---

### 3.2 `Dao.Core.NumberGenesis`（Route A 模块 1）：从局部操作律推出计数

> **路径：** [`formal/Dao/Core/NumberGenesis.lean`](../../../formal/Dao/Core/Number/NumberGenesis.lean#L1-L1860)  
> **硬纪律：** 核心 `§§1–4` **零 `Init.Nat`、零 `List`、零 `Fin`**，也不调用内部使用 `List` 的 `Continuation.sameIffBestSound`；所有 `Nat`/`List` 桥接严格隔离在 `§5` 后置适配器中。顶层开启 `autoImplicit false`、`genInjectivity false`、`backward.match.sparseCases false`，严格 `#[]` 零公理。

1. **§1 行为商与「推出同份」而非「预设同份」**（[L94–L386](../../../formal/Dao/Core/Number/NumberGenesis.lean#L94-L386)）
   - 定义 `UnitSystem (S : Type u) (I : Type v) (C : Type w)`（含 `empty`、`addAct : I → S → S`、`removeAct : S → S`、`ask : C → S → Prop` 及显式 `seedTag : I`，不用 `[Nonempty I]` 选择公理）。
   - 经 [`Persistence.BestSound`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) 定义零 `List` 共归纳行为等价 `BehEq`（双侧同步接收**同一个**外部操作 `addAct k` 或 `removeAct`，保持 `Observation.ContextEq ask`）。
   - **旗舰定理 `sameUnitOfLocalOpLaws`**：从五字段 `LocalOpLaws` 出发——含 `emptyIsEmpty`、`addNotEmpty`、`askFactors`（只要求 `(isEmpty s ↔ isEmpty t) → (U.ask c s ↔ U.ask c t)`）、`removeAdd`、`removeEmpty`——通过 `Persistence.Lfp` 构造同步生成关系 `SyncGen`（证明期间允许左右标签不同，外部 `BehEq` 仍维持同操作），经 `SoundFor.withinBest` **推出** `SameUnit`：`∀ i j x, AddReach x → BehEq (addAct i x) (addAct j x)`。
   - **重要前提边界（防夸大）**：`askFactors` **不保证**空与非空可分——若取 `ask := fun _ _ => True`，`LocalOpLaws` 五条全满足但所有状态坍缩为一个等价类。因此 `emptySeparatedOfLocalOpLaws` **本定理另需**可观察空判（`cEmpty` 与 `hObs`；注意常量反模型仅说明五条局部律本身不足，并未证明这一特定附加假设在逻辑上是唯一必要条件）。
   - **反例 `tagQuestionBreaksSameUnit`**：一旦加入单条读取标签或形状的问题，`SameUnit` 当场破裂。
2. **§2 构造性 `InitialUnfolding`（Lawvere NNO）与 3 分法 `Lfp` 诚实拆分**（[L388–L900](../../../formal/Dao/Core/Number/NumberGenesis.lean#L388-L900)）
   - 用逐点唯一性 `∀ x, f x = fold b t x` 替代 `f = g`（避开 `funext`），证得 `stepNeZero`、`predOpt` / `stepInj`、`induct` 及同宇宙唯一逐点同构 `InitialUnfolding.uniqueIso`（[L477](../../../formal/Dao/Core/Number/NumberGenesis.lean#L477)）。
   - **拒绝虚假等价 `InitialUnfolding ↔ Lfp`**：严格拆分为三步——
     1. `initialImpliesLfpGenerated`：`InitialUnfolding` 蕴含 `Lfp` 生成（`NoJunk`）+ `stepNeZero` + `stepInj`；
     2. `lfpGenSepImpliesUniqueRelRec`：`Lfp` 生成 + 两分离律蕴含 `Prop` 层的关系递归存在唯一性（零 `Classical.choice`）；
     3. `initialOfComputableDecomp`（[L588](../../../formal/Dao/Core/Number/NumberGenesis.lean#L588)）：把「`Prop` 里知道唯一答案存在」与「`Type` 层拥有可计算的数据级 `fold`（需可计算 `Decomp` / 良基递归）」明确分开。
   - **乘法来自自同态复合**：定义 `add`、`one`、`mul`、`le`，接通 [`OrderedScale.interchangeIffCommAssoc`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) 与序消去，并证得 `additiveHomEqMulOne` 与 **`endoCompEqMul`**（可加自同态的逐点复合即乘法）。
3. **§3 行为商 ↔ `InitialUnfolding` 桥与合并加法**（[L902–L1076](../../../formal/Dao/Core/Number/NumberGenesis.lean#L902-L1076)）
   - 在**额外给定** `init : InitialUnfolding N`（及可观察空分离）下，经 `iterAdd` 证明覆盖性 `reachAllCoveredByIterAdd`（[L1012](../../../formal/Dao/Core/Number/NumberGenesis.lean#L1012)，同时对 `addAct` 与 `removeAct` 可达）、单射性与行为等价充要 `iterAddInjIffBehEq`、标签无关性 `iterAddTagIndep` 与操作兼容性。
   - **`independentMergeInducesAdd`**：在**典型代表 `iterAdd m`、`iterAdd n`** 上，当显式 `merge : S → S → S` 以 `empty` 为单位元且满足 `merge x (addAct i y) ~ addAct i (merge x y)` 时，合并在代表元上诱导加法。**注意：** 其签名不含对任意非典型等价元的一般行为同余前提；向任意商元推广需另证同余。
4. **§4 异构分叉树见证 `Stock Tag` 与操作切换二分**（[L1078–L1836](../../../formal/Dao/Core/Number/NumberGenesis.lean#L1078-L1836)）
   - `inductive Stock (Tag : Type u) | empty | node (left : Stock Tag) (item : Tag) (right : Stock Tag)`（零 `Nat`、零 `List`），配 3 标签 `TreeTag` 与 3 种真正不同的 `stockSplit` 规则（左挂、右挂、根部重平衡生成双非空子树）。
   - 证明 `stockHeterogeneousShapesDiffer`、`stockSatisfiesLocalOpLaws` 与 `stockBranchQueryBreaksSameUnit`（[L1313–L1328](../../../formal/Dao/Core/Number/NumberGenesis.lean#L1313-L1328)，把 `ask` 换成**左支空判 `leftEmpty`** 后 `SameUnit` 即破）。
   - **旗舰索引定理 `operationSweepQuotientDichotomy`**（[L1678](../../../formal/Dao/Core/Number/NumberGenesis.lean#L1678)，汇总以下四个独立定理）：
     1. `addOnlyCollapsesToTwoStates`（只加 + `isEmpty` → 2 态 `{empty, nonempty}`）；
     2. `addOnlyParityCollapsesToModTwo`（只加 + 奇偶、**无 `remove`** → `ℤ/2ℤ`）**配对 `parityPlusRemoveRestoresFullCount`**（恢复 `remove` 立刻击穿模 2 坍缩，分开 `0` 与 `2`！）；
     3. `addOnlyThresholdCollapsesToTruncated`（只加 + 阈值 2、**无 `remove`** → 3 态 `{0, 1, ≥2}`；注：`CapTwo` 为独立 3 态饱和载体，为避免耦合保持独立）；
     4. 加 + `remove` + `isEmpty` → 无界计数商。
   - **`sharedSourceBreaksMergeAdditivity`**：共享源头的并发合并破坏 `merge x (add i y) ~ add i (merge x y)`，并经 [`Observation.agreeRefutesClosedCert`](../../../formal/Dao/Core/Kernel/Observation.lean#L258) 分裂 `(1, 1)` 的计数证书。
5. **§5 后置适配器（严格隔离于核心之外）**（[L1838–L1860](../../../formal/Dao/Core/Number/NumberGenesis.lean#L1838-L1860)）
   - `natInitialUnfolding : InitialUnfolding Nat`（仅作模型存在性核对）与 `behEqIffContinuationSame`（调用 [`Continuation.sameIffBestSound`](../../../formal/Dao/Core/Kernel/Continuation.lean#L47)）。

---

### 3.3 `Dao.Core.ScaleObstructions`（Route A 模块 2）：量何时坍缩、何时失真、何时不可通约

> **路径：** [`formal/Dao/Core/ScaleObstructions.lean`](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L1-L1146)  
> **硬纪律：** 严格区分**序消去**（[`Persistence.RightCancellative`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean)：`a + c ≤ b + c → a ≤ b`）与**等式消去**（`RightEqCancellative`：`a + c = b + c → a = b`）；复用仓内 [`lv3SatScale`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L673)、[`lv3MaxScale`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L690)、[`boolXorGroup`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L335)，不重复造 `C3` 表；严格 `#[]` 零公理。

1. **§1 局部非重复轨道与有限 `OrderedScale` 坍缩**（[L80–L281](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L80-L281)）
   - `rightEqCancelOfOrderCancel`：在反对称 `OrderAntisymm` 下，序消去推出等式消去。
   - **`nonZeroNonnegCancelOrbitNoRepeat`**（**不需要 `Interchange` 或结合律**）：任何满足反对称、`∀ x, 0 ≤ x` 的 `OrderedScale`，只要某个非零增量 `v ≠ 0` 的右平移 `x ↦ x + v` 单射，轨道 `iterMap (· + v) n 0` 永不重复。
   - `finiteCancellativeOrderedScaleTrivial`：经 `Arithmetic.revisitsWithin`（零 `DecidableEq V`），任何有限、反对称、非负、满足等式消去的 `OrderedScale` 必平凡坍缩到 `∀ v, v = zero`。
   - **3 个真正的前提锐度见证**（缺一即不坍缩）：丢掉 `RightEqCancellative` → `lv3SatScale`；丢掉非负 `∀ v, 0 ≤ v` → `boolXorGroup` 配 `Eq`；丢掉 `OrderAntisymm` → `boolXorGroup` 配 `fun _ _ => True`。（与「序不决定加」的 [`scaleAddNotDeterminedByOrderWitness`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L708) 分开陈述，不混为一谈。）
2. **§2 Grothendieck 稳定化与一般群同态坍缩**（[L283–L461](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L283-L461)）
   - 无需 `Quot.sound`，直接用差对等价 `grothEq`（在 `Interchange` 下自反、对称、传递）证明 `grothEmbedInjectiveIffEqCancel`、`idempotentCollapsesToZeroInGroth` 与 `absorbingCollapsesAllGroth`。
   - **`groupHomCollapsesGrothEq`**：对于**任意（不必交换的）** [`GroupStruct`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L70) 与任意可加映射 `h : V → H`，`a + k = b + k → h a = h b`（注：签名含未用参数 `_hZero`）。推论：一切群同态把幂等元（`lv3MaxScale`）压成单位元 `G.one`（[L70–L78](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L70-L78)），并把含吸收顶元的整个 `lv3SatScale` 全部压成 `G.one`。
3. **§3 三类信息损失机制严格分离**（均接 [`Observation.agreeRefutesClosedCert`](../../../formal/Dao/Core/Kernel/Observation.lean#L258)，[L463–L565](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L463-L565)）
   - 代数群化损失（`nonCancelGroupHomSplitsScale`）：`lv3SatScale` 在任何群同态下都丢失 `.z` 与 `.o` 的区别；
   - 历史 → 净余额损失（`netBalanceHidesIntermediateFloorBreach`）：路径 `1 → 0 → 1`（第 1 步击穿底线 `floor = 1`）与路径 `1 → 2 → 1`（全程守线）起点同为 `1`、终点同为 `1`、净变动同为 `0`，**与 `Nat → Int` 的单射性形成鲜明对照**；
   - 共源求和损失（`sharedSourceSumSplitsSurvival`）：两组元器件数量同为 `2`，单源中断下生存结果相反。
4. **§4 通约校准、零消去证伪、伪通约删除与整数钱包缝隙**（[L567–L1146](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L567-L1146)）
   - **`calibratedTradeLinearIff`**（补回 [`Trade.lean#L76`](../../../history/explorations/direction-review-20261216/commensurability/Trade.lean#L76) 的全部前提，严格 `#[]` 零 `omega`/`simp`）：在 `Nat × Nat` 上给定总**预序** `R`（`total`、`trans`，非反对称全序）、`background`、**`second : ∀ a b, R (0, a) (0, b) ↔ a ≤ b`**、`0 < p` 与精确平手 `(p, 0) ~ (0, q)`，证得 `R x y ↔ q * x.1 + p * x.2 ≤ q * y.1 + p * y.2`；并附 **`trivialPreorderNeedsSecond`**（`R _ _ := True`）证明 `second` 不可省略。
   - **`threeComparisonsRefuteAdditiveScale`**：在仅具交换结合 `+` 与反自反、成对可加严格关系 `lt` 的**任意**载体上（**不需要消去、减法或全序**），把 `(1,0) > (0,1)`、`(2,1) > (1,2)`、`(0,2) > (2,0)` 直接相加即得完全相同的 6 项和而自相矛盾；并附单调非可加协同见证 `synergyScore (a, b) = 4*a + 3*b + (if a == 0 && b ≥ 2 then 3 else 0)`。
   - **`pseudoCommensurabilityDeletionIndistinguishable`**：两个世界 `worldEarlyNotice`（早通知消除滞后改签费，全局统一价 `80`）与 `worldLateHidden`（晚通知保留 `500` 附加费，但把受影响请求从可见报表里删掉，完整世界交叉差 `420 ≠ 0`）拥有**逐字相同的 `visibleReport`**，推翻一切仅读可见报表的审计器；补入含 `unlistedCount` 的 `rosterReport`（[L949–L975](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L949-L975)）即可恢复分离。
   - **`integerWalletOrderVsExactPriceGap`**（对照 [`Price.lean`](../../../history/explorations/direction-review-20261216/commensurability/Price.lean#L85-L129)）：交叉差为 `1`（`k(0,0)+k(1,1) = k(0,1)+k(1,0) + 1`）时，不存在精确统一价分解 `p(x) + b(c)`，但在整数单位钱包下仍容许安全全序；对该非可分成本表做倍增/半单位缩放会**摧毁一切安全全序比较**（而非构造统一价）。
   - 简要桥接 [`Composition.totalSafeIffNested`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean)、[`ScaleUnit.ziArchimedeanUniformStepExhausts`](../../../formal/Dao/Core/Structure/ZiOperator.lean) 与 [`ScaleUnit.zenoDyadicDrawInfiniteRunWitness`](../../../formal/Dao/Core/Structure/ZiOperator.lean)。

---

### 3.4 `Dao.Alignment.UnitFormation`（Route B 模块 3）：成一 → 失灵 → 破一升维与带界之量

> **路径：** [`formal/Dao/Alignment/UnitFormation.lean`](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)  
> **硬纪律：** 不重复别名化已有 `Observation` 定理；在 `§4` 仅导入 `Dao.Core.NumberGenesis` 做投影级 `Stock` 汇合桥（未打包独立的 `ScaleObstructions` 合取项）；严格 `#[]` 零公理。

1. **§1 反「过家家」竞争机制与贴步数投影墙**（[L97–L354](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）
   - 4 个机制模型在未扰动窗口 `t = 0, 1, 2, 3` 产生**逐位相同**的动作轨迹（`fourRivalsAgreeOnUnperturbedTrace`），4 项反事实干预各自从真实转移函数推导出分歧动作（详见 [§四](#rivals)）。
   - 调用 [`Unfolding.projectedTraceIff`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L232) 证明 `stepTaggingPreservesBlindPolicy`（只给状态贴上步数索引不会增强盲策略的存活核）与 `openingStepReadoutExpandsControl`（一旦允许策略读取步数，时控能力才真正扩展）。
2. **§2 同一状态/转移骨架上的 Phase 1–4（诚实标明外部域扩张与选定恢复协议）**（[L356–L881](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）
   - **Phase 1（安全成一）**：源头互不重叠/成熟度均一（`phase1Domain`）时，标量计数 `totalCount` 精确支撑闭环安全策略 `safeInitialPolicy` 并维持 [`Persistence.ViabilityKernel`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)。
   - **Phase 2（外部扩大容许域：同数不同命）**：注意 `itemNext` 本身不会增加 `juvenile` 或把 `breeding` 从 `2` 降至 `1`；因此 Phase 1→2 是**外部扩大容许域**至 `shiftedDomain = {stateHealthy, stateMixed}`（[L524](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)），而非过程内生的可达漂移。在此域上 `totalCount` 仍精确为 `2`，但 `shiftDestroysScalarPolicy`（[L538](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）通过 [`Observation.Response.conflict`](../../../formal/Dao/Core/Kernel/Observation.lean#L819) 证伪任何只读 `totalCount` 且满足 **`nonProbeOK`**（明示禁止 `.probe` 并要求单步立即维持 `2 ≤ breeding`）的公共动作；`scalarRewriteCannotHealUnitSplit` 直接调用 [`DistinctionGenesis.coarseRewriteCannotEscapeCollapse`](../../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L87)。
   - **Phase 3（一条充分的代价探测恢复协议）**：`itemChannel`（[L609](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）现已在信道层强制**仅 `.probe` 动作返回 `probeReadout`**（其余动作返回 `false`）。`costlyProbeRestoresClosedLoopViability`（[L649](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）证明：在给定的 `shiftedDomain = {stateHealthy, stateMixed}` 上，两态均满足该预算，所选探测与恢复协议 `[.recoverMature, .recoverMixed]` 均能通过 `HandoffPostRecoverable` 并进入活的 `ViabilityKernel`。**诚实边界：** 该预算是所选协议的资源与时间要求；若放宽至完整的 `itemNext` 动作集，另有更廉价的恢复办法（`.harvest` / `.conserve`），因而它并非所有恢复策略的必要条件。仅凭预算充足也不能保证任意状态可恢复（例如 `stateBarren` 预算充足但零亲鱼，依然无法恢复），且付款/观察/控制三角色此处合并在单一主体内。
   - **Phase 4（关键反「过家家」分离）**：
     - **`identifiedYetUnrecoverableWitness`**（[L816](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）：初始标量计数完全相同，代价探测 100% 准确分清了分裂状态，**却没有任何后续动作或有限迹能恢复存活**（「辨清却已无可挽回」）；
     - **`probeCostBreachesFloorWitness`**（[L858](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）：支付 `probeCost` 本身把储备压到不可逆底线之下，连「搞清真相」这一步都会摧毁存续。
   - **诚实备注**：数学上任意偶对 `(u₁, u₂)` 总能用配对函数编进一个 `Nat`；这里的不可能性针对的是**旧**标量计数 `totalCount`（及其固定内部重写），不是任意哥德尔编码。
3. **§3 四护卫 `GuardedScalar`（带界之量）、Phase-1 实例认证、四向独立性与非空转 `独 ⊭`**（[L883–L1624](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）
   - 精确定义四护卫（注：`ScalarSystem` 本身不含成本、死线、承受者或消去字段；这些见 §2 与 `unitizationWeightNotEntailed`）：
     1. **`Domain`**：`init` 与 `ref` 位于有效域且在全部语境下存活；
     2. **`Readable`**：有效域归属与 `SafeStep` 状态通过观察窗 `obs : S → O` 可读（不要求任意两态的分数比较本身可读）；
     3. **`OrderSound`**：**当前这一个**标量函数 `score : S → V` 配序 `leV` 在全部覆盖语境下保持存活（`orderSoundImpliesNestedProfiles` [L944](../../../formal/Dao/Alignment/Theory/UnitFormation.lean) 在 **`leV` 为 `TotalPreorder` 且与 `P.le` 一致**前提下，经 [`Composition.totalSafeIffNested`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean) 推出 `NestedProfiles`）；
     4. **`Executable`**：每个域内态都存在满足 `SafeStep` 的可容许动作。
   - **量词精确区分（防 `∀∃ ≠ ∃∀` 夸大）：** 一般定理 `guardedScalarGuidesSafePolicy`（[L968](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）证明（1）每个被占据的观察纤维存在一个公共 `SafeStep` 动作；（2）存在公共策略等价于存在公共选择器；（3）**任意给定**满足该条件的公共选择器保持全程 `ViabilityKernel`。无选择公理的**构造性策略存在定理**是有限菜单版 `guardedScalarFiniteMenuPolicy`（[L1084](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)），需额外给定有限状态/动作表、默认动作、可判定观察相等与正确的布尔检验器。
   - **真实生命周期实例认证 `phase1ScalarSysGuarded`**（[L1596](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）：将 `totalCount` 实际实例化为 `phase1ScalarSys`（[L1475](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)），通过显式观察 `(totalCount s, decide (phase1Domain s))` 恢复有效域归属（注：此布尔位是满足 `GSReadable` 的一种编码方式，直接暴露完整状态亦可满足），在 `{.harvest, .conserve}` 上逐项证齐四护卫。**诚实边界：** 其 `orderSoundOk` 仅由目标态入域即推出 `itemGuard`（忽略了分数不等式）；真正体现计数意义的对应关系在 `phase1SafeStepIff` 与 `phase1SafeUnitizationViable`。
   - **4 向逻辑独立性反例**（每条均显式证明**其余三项成立**，仅缺失指定一项即破防；注：它们证明四护卫彼此逻辑独立，并非在每个具体生存问题上都必然无存活策略）：
     - `dropDomainBreaksSafety`（[L1148](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，缺 `Domain`）
     - `dropReadableBreaksSafety`（[L1218](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，缺 `Readable`：反证跨 `{splitA, splitB}` 的公共策略失败；单从 `init = .splitA` 出发常选 `.actA` 仍可存活）
     - `dropOrderSoundBreaksSafety`（[L1306](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，缺 `OrderSound`：允许选 `.pickGood`，但 `score bad = 2 > 1 = score good` 使不安全动作 `.pickBad` 通过 `SafeStep` 认证）
     - `dropExecutableBreaksSafety`（[L1362](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，缺 `Executable`：高分安全态不可达/死路）
   - **非空转 `独 ⊭`（`unitizationWeightNotEntailed`）**（[L1439](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）：两个交换权重 `weightFavorA = (2,1)` 与 `weightFavorB = (1,2)` 同时满足全部动力学律、校准总量 `3` 与生存底线，却在真实决策上选出相反动作并落到**明确不同的后果承受者（`bearerA` vs `bearerB`）**，实例化 [`Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L163)。
4. **§4 投影级 `Stock` 汇合桥（`NumberGenesis` + `UnitFormation`）**（[L1626–L1821](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）
   - 载体 `StockItemState`（[L1632](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）直接以两棵 `NumberGenesis.Stock NumberGenesis.TreeTag` 承载成熟与幼体种群，通过 `stockTotalCount_eq_totalCount`（[L1668](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，调用 `NumberGenesis.stockToNJoin`）与 `stockBehEq_iff_stockCount_eq`（[L1674](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）接通 `ItemState`。
   - **真正无标签树形不等：** 大小 3 的 `treeThreeBalanced`（[L1700](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，根节点左右双非空子树）与 `treeThreeLeft`（[L1705](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)，根节点仅左支非空，其左子节点另含右支）满足 `¬ sameUnlabeledShape`，却在 `stockSys` 下 `BehEq`（均计为 `3`）。
   - **投影级汇合定理 `stockUnifiedConvergenceBridge`**（[L1739](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）：汇总（1）派生 `SameUnit`、无标签树形不等但 `BehEq`、以及成熟态经 `toItemState` 投影入活 `ViabilityKernel`；（2）`StockItemState` 上的 `stockTotalCount`-闭证书不可能定理与投影后的 `nonProbeOK`/重写壁垒；（3）信道门控探测恢复协议 vs `stBarren` 不可挽回见证。**诚实边界：** 转移仍在 `ItemState` 中执行（并非提升后的 `StockItemState` 转移模拟）；`ScaleObstructions` 为独立结果，不再作为无关合取项打包其中。

---

<a id="phase2-modules"></a>
### 3.5 第二阶五模块主链（Phase 2）：从「无预给零」到「计数器机与诚实边界」

> **主链：** **`ZeroBoundary`（无 `empty` 零与边界）→ `StockInitiality`（直接 `Stock` 商初对象与 `CanonicalStock` 严格重建）→ `NumberArithmetic`（任意 `InitialUnfolding` 上的零-`Nat` 完整算术）→ `ModalFixpoint`（正模态 μ-演算与无穷近似分离）→ `CounterMachine`（有限控制 Minsky 计数器机与三条诚实边界）**。  
> **共同纪律（严格区分手写代码、传递依赖与编译器生成项）：** 五模块均为 Rank-0 `Dao.Core.*` 模块，顶层开启 `autoImplicit false`、`genInjectivity false`、`backward.match.sparseCases false`，严格 `#[]` 零公理（零 `.injEq` `propext` 豁免）。**手写**定义、命题与证明实现在核心章节零 `Nat`/`List`/`Fin`/`sizeOf`（`CounterMachine §5` 后置适配器严格隔离于核心之外）。但必须如实注明两项边界：① **显式传递 `List` 例外**：`ModalFixpoint.nuGuardBoxEqViabilityKernel`（§2）调用 `Persistence.ViabilityKernel` / `kernelIffGfp` → `Unfolding.Reach` → `Unfolding.Trace`（`List Action` 索引），与独立于 `Trace` 的 §1/§3 模态语义区分开；其余传递导入（`Observation`、`Persistence`、`NumberGenesis §5`）在无关章节含 `Nat`/`List`；② **编译器生成 `SizeOf`**：Pinned Lean `v4.30.0-rc2` 默认开启 `genSizeOf`/`genSizeOfSpec`（五模块均未关闭），因此数据归纳类型带有编译器生成的 `Nat` 值 `SizeOf` 声明，`collectAxioms` 不会排除它们。因此 `#[]` **绝不**冒充传递层或编译器生成层的零 `Nat` 依赖。

| 模块 | 行数 | **核心已证 `#[]` 定理（精确源码锚点）** | **显式前提与诚实边界（`DE-30`）** |
|---|---|---|---|
| [`Dao.Core.ZeroBoundary`](../../../formal/Dao/Core/Number/ZeroBoundary.lean) | 861 | §1：`PreZeroSystem`（无 `empty` 字段）、`PreBehEq`、`preBehEqIffUnitSystemBehEq`（L140）、`boundaryZeroUniqueUpToBehEq`（L248，仅作基本唯一性引理）。<br>§2：`neutralOfCancellativeIdempotent`（L277）、`neutralOfLocalNoEffect`（L300）、`neutralOfLocalNoEffectLeft`（L317）、数据级 `stabilizeFromDrain` 与 `boundaryZeroOfDrainStabilization`；反例 `boolOrIdempotentNotNeutralWitness`（L410）、`noBoundaryZeroInStrictMergeWitness`（L506）。<br>§3：同一 `Bool × Bool` 载体三边界 `worldB1`/`worldB2`/`worldB0`：`zeroIsBoundaryRelative`（L615）、`wideningBoundarySplitsZero`（L648）、`partialShrinkMergesNonzeroWithZero`（L666）、`totalShrinkDestroysNontriviality`（L678）。<br>§4：操作桥 `strictBridgeToNumberGenesis`（L692，需 `LocalOpLaws`+`cEmpty`+`hObs`+`seedTag`）、`behavioralBridgeToNumberGenesis`（L781，需 `BehOpLaws`）；后续表征定理 `behBridgeIterAddBijection`（L797）；失桥反例 `boolOrDrainCollapseFailsRetrieval`（L820）、`idOpsFailEmptySeparation`（L842） | 显式假定 `Acc` 可终止耗取、可构造稳定判据、模 `PreBehEq` 可消去结合同余合并与幂等/局部无效应；`BehOpLaws` 另需模 `PreBehEq` 取回、空分离与非坍缩。**`behBridgeIterAddBijection` 另需外部 `(init : InitialUnfolding N)`**，且覆盖范围限于 `ReachAll` 模 `BehEq`。不解释离散载体或耗取算子的物理来历 |
| [`Dao.Core.StockInitiality`](../../../formal/Dao/Core/Number/StockInitiality.lean) | 820 | §1：原始异质树否定定理 `rawStockRemoveHasNoStrictReconstructionAnyStep`（L136）、`rawStockRemoveHasNoStrictReconstruction`（L154）。<br>§2：零 `Nat` 耗取归纳 `stockJoinInduct`（L171）、`stockDrainInduct`（L182）、数据级 `SetoidInitial` / `setoidInitialUniqueIso`（L191/L242）、`stockRecAcc`（L318）与 **直接 `stockSetoidInitial`**（L496，不借任何外部 `InitialUnfolding`）。<br>§3：右脊子类型 `CanonicalStock := { x : Stock TreeTag // IsCanonical x }`（L534）、可计算 `stockPredOpt`（L582）/`normalizeStock`（L607，经 `WellFounded.fix` 与 `stockPredOptAcc`），6 条归约律（`normalizeEmbed` L646、`embedNormalizeBehEq` L658、`normalizeEqIffBehEq` L671、`normalizeAdd` L686、`normalizeRemove` L708、`normalizeJoin` L724）与原生 **`canonicalStockInitial`**（L801） | 模块头部四层阶梯为**概念对照**（`NumberGenesis §2` 的 `LfpGenerated` 针对普通零/后继代数，而 `stockSetoidInitial` 在 `Stock TreeTag` 上走自身结构归纳）。外部选定前提为归纳载体 `Stock TreeTag`、具体插取操作与标签盲观察策略；**`LocalOpLaws` 在该具体模型上为已证定理**（`NumberGenesis.stockSatisfiesLocalOpLaws`），并非传给初对象构造的外部参数 |
| [`Dao.Core.NumberArithmetic`](../../../formal/Dao/Core/Number/NumberArithmetic.lean) | 874 | §1：`lt`、反自反/传递/全序、`ltTrichotomy`（L209）、`isZeroB` / `leDec` / `decEq`（`N.fold` 进 `ULift Bool`）、`leDecTrueIff`（L329）、`decEqTrueIff`（L405）。<br>§2：`predSat` / 饱和减法 `sub`、`addSubCancel`（L525）、`subAddCancelOfLe`（L536）、`initialPositiveFloor`（L546）、`initialZeroFloorVacuity`（L566）、`initialZeroFloorSeparates`（L571）。<br>§3：仅由 `N.induct` 证 **`ltAcc`**（L579），单**外层** `N.fold` 欧氏 `divMod`（L605，步函数调用内含 `N.fold` 的 `decEq`；显式 `divModZero` 回退 `(N.zero, a)`），`divModSpec`（L672）、`divModUnique`（L709）。<br>§4：三角数 `tri`（单外层 `N.fold`，步函数调用 `N.add`）、`pair`（L761）、`unpair`（L814）、`pairDiagStep`（L776）、`pairUnpair`（L826）、`pairInj`（L844）、`unpairPair`（L870） | 以任意 `N : InitialUnfolding A` 为前提，不解释 `zero`/`step`/`fold` 的物理来历；不依赖 `StockInitiality`。除零约定为全函数回退 `(N.zero, a)`，非零假设由 `divModSpec`/`divModUnique` 显式要求 |
| [`Dao.Core.ModalFixpoint`](../../../formal/Dao/Core/Number/ModalFixpoint.lean) | 1022 | §1：显式嵌套 `μ`/`ν` 变量绑定语法 `MuFormula`、`evalMuMono`（L200）、`evalMuUnfoldLfp`（L239）、`evalMuUnfoldGfp`（L247）、`nestedShadowingFormulaWitness`（L485）。<br>§2：桥接 `Persistence`/`Guarantee`：`nuGuardBoxEqViabilityKernel`（L648，**显式传递 `List` 例外**）、`muReachTargetEqEventually`（L677）、构造性对偶 **`notMuReachIffNuAvoid`**（L721）、单向 `muBadImpliesNotNuSafe`（L764）、**拒绝虚假互补** `notNuSafeConverseImpliesDeMorgan`（L809）；死锁边界 `boxVacuousAtDeadlock`（L853）、`guaranteeCanFalseAtDeadlock`（L860）、`guaranteeCanEqEnabledBoxOnSingleAct`（L871，`hUnique` 允许死锁，仅保证「至多一个启用动作，若启用必为 `a`」）。<br>§3：任意 `N : InitialUnfolding A` 上 Kleene 近似 `muDiamondIffExistsApprox`（L930）与无限分叉分离见证 **`infBranchingExceedsOmegaWitness`**（L981，伴随 `infBranchProgress` L969 排除死锁空真） | 不声称构造性 `¬ν(G∧□X) ↔ μ(¬G∨◇X)`；无语法取反范式化，`notMuReachIffNuAvoid` 显式假设互补原子 `notT`；`nuGuardBoxEqViabilityKernel` 因复用 `Unfolding.Trace` 而具传递 `List` 依赖；非直谓 `Prop` 不动点 `Lfp`/`Gfp` 的直谓化仍开放 |
| [`Dao.Core.CounterMachine`](../../../formal/Dao/Core/Number/CounterMachine.lean) | 2474 | §1：零 `List`/`Nat`/`Fin` 的 `FinCover` 与 `FinCounterMachine PC Reg`、`cmHaltsIffMuFormula`（L616）、`cmNeverHaltsIffNuFormula`（L633）、`cmNotHaltsIffNeverHalts`（L665）、`cmHaltsIffExistsStep`（L706）。<br>§2：直连 `Stock TreeTag`（`StockConfig`/`smStep`）的 `stockMachineStepRefines`（L947）、`stockMachineRunRefines`（L1007）、`stockMachineHaltsIff`（L1038）、`stockMachineTagIndep`（L1053）。<br>§3：实机执行验证四程序（已验终点预算，停机态驻留，签名不另断言首次停机极小性）：`addProgramRunsExact`（L1196）、`doubleProgramRunsExact`（L1552，纯 `decOrZero`/`inc`/`inc`）、`zeroBranchProgramOnZero`/`OnPos`（L1623/L1643）、`loopProgramNeverHalts`（L1687，`ν`-不变式 `fun _ => True`，在单态 `LoopPC` 上外延等于 `c.1 = .spin`）。<br>§4：三条诚实边界——① **具体构造**对角翻转变换 `diagFlipMachine`（`diagFlipHaltsIffOutputZero` L1877）与**条件化**家族不可判定性 **`noInternalDiagonalHaltingDecider`**（L1952，对外部给出的、假设 `hasDiagFlip` 语义封闭的 `DiagFamily` 全称量化，含任意外部 `enc`/`initRegs`）；② `countdownPrefixSplit`（L2153）与 **`soundNonhaltingCertMissesLoopMate`**（L2229，零 `funext`）；③ 数据级 `runTotal`（L2270，`ltAcc` 构造）、**`rankedCounterMachineRunTotal`**（L2361）、`loopHasNoDecreasingRank`（L2387）。<br>§5（隔离适配器）：`countdownFiniteLogSplit`（L2412）、`wallTaintDischargeEffPreservesOtherBits`（L2441）、`rankedMachinePromotesViaStepMachine`（L2452） | **明确不宣称**：完整 TM↔双计数器机编译等价、一般 Rice 定理、停机循环见证证明超越原始递归、外部图灵普适性，或已在本模块构造出具体封闭 `DiagFamily` 实例；`WallTaint.dischargeEff` **仅**清除 `hasEff` 而保留 `hasS2`/`hasS3`/`hasU` |

#### 第一阶遗留开放项的第二阶结清状况

| 第一阶遗留开放项 | 第二阶处置 | 诚实状态 |
|---|---|---|
| 「无预给 `empty` 如何得到零？」 | `ZeroBoundary` §2–§4（无 `empty` 签名、耗取稳定点生成定理、三边界迁移、`BehOpLaws` 桥；`behBridgeIterAddBijection` 另需外部 `InitialUnfolding N`） | **部分结清**：给出充分条件与失败反例；一般系统如何自发取得稳定可消去耗取仍开放 |
| 「仅由异质树操作律直接构造初对象，而非外部预给 `InitialUnfolding`」 | `StockInitiality` §2（`stockSetoidInitial`）与 §3（`canonicalStockInitial`） | **已结清（在 `Stock TreeTag` 上）**：无需任何外部 `InitialUnfolding`，且 `LocalOpLaws` 在该模型上由 `NumberGenesis.stockSatisfiesLocalOpLaws` 证出（外部输入为载体、插取操作与标签盲观察） |
| 「`InitialUnfolding` 上的完整初等算术（序/减法/除余/配对）」 | `NumberArithmetic` §1–§4（零手写 `Nat`、`ltAcc`、单外层 `fold` `divMod`、`pair`/`unpair`） | **已结清**（依赖 `InitialUnfolding`） |
| 「从固定不动点走向可嵌套模态时序与程序边界」 | `ModalFixpoint` + `CounterMachine`（`μ`/`ν`、无穷分叉、直连 `Stock`、四实机程序、三条边界） | **部分结清**：已具体构造 `diagFlipMachine` 翻转变换，而无判定器定理对外部假设 `hasDiagFlip` 语义封闭的 `DiagFamily` 成立；前缀盲区与良基秩全函数已证；**完整 TM↔2-计数器编译等价**仍开放 |
| **持续保留的四项核心开放问题** | ① 一般物理/生物系统如何获得稳定可消去耗取；② `Q14`：无预喂观察/操作的主体如何习得成一与改法；③ 完整图灵机 ↔ 双计数器机编译等价；④ 现实实证适用性（含 `q14-q15-genesis-followability-v1` 在线实证） | **全部维持开放** |

<a id="phase3-modules"></a>
### 3.6 第三阶（Phase 3 / Route 2）：从理生复数——无坐标 `QuadStock` 四拍操作商、广义泛性质与复结构代价

> **定位与关联：** Rank 0 `Dao.Core.Number.*` 严格 `#[]` 零公理（`autoImplicit false`、`genInjectivity false`、`backward.match.sparseCases false`），手写代码零 `Nat`/`Int`/`Rat`/`List`/`Fin`/`sizeOf`/`Quot`/`funext`/`sorry`/`axiom`/`omega`/`simp`（且零 `Nat` 子串标识符）；完整复量子复合律、Renou 网络与双 rebit 相对手性统一桥 [`ComplexGenesisBridge.lean`](../../../formal/Dao/Analysis/Geometry/ComplexGenesisBridge.lean)（Mathlib Rank 1 `Dao.Analysis.Geometry`，`Horizon` 层）见 [《双缝的条纹消失以后》· 从复合规则到复数（Route 3）](../QUANTUM-AND-RECONTACT.zh.md#complex-from-composition)，Rank 3 零公理相位干涉与双主体手性失明桥见 [`PhaseAlignmentWalls.lean`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean)（[§六](#alignment-blindness)）。  
> **`DE-30` 诚实边界：** ① 不宣称构造了实数到复数的完备化 `ℝ → ℂ`；② 不宣称代数基本定理 / 代数封闭性；③ 不作物理量子力学或新物理发现宣称；④ Lean `v4.30.0-rc2` 默认开启 `genSizeOf`/`genSizeOfSpec`，数据归纳类型仍含编译器生成的 `Nat` 值 `SizeOf` 声明，`collectAxioms` 不排除它们；⑤ `Q14`（无预喂读法的主体如何自己习得成一与四拍转向）以及 `docs/LOOP.md` `L5`/`L10`/`L11` 维持开放；⑥ `wen/wen-native/*.wenz` 与 `wen/atlas/*` 零改动。

| 模块 | 行数 / 声明数 | **核心已证 `#[]` 定理与结构（精确源码锚点）** | **显式前提与诚实边界（`DE-30`）** |
|---|---|---|---|
| [`Dao.Core.Number.ComplexAlgebra`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean) | 2,735 / 403 总常量（348 非内部，严格 `#[]`） | §1 规范整数 [`Signed`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L325)（无 `Quot` 唯一范式，全部 `OfNat` 标识符已重命名为 [`signedOfInitial`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L399) / [`signedNegOfInitial`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L405)，代码零 `Nat` 子串）：[`signedCommRing`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L944)、[`signedOrderedRing`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1117)、[`signedAdditiveHomEqMulOne`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1160)（已移除未用局部 `h1`）、[`noHalfInversionOnSigned`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1229)（标量与加性映射均无 `J² = -I`）、Grothendieck 桥 [`signedEquivGrothEq`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1261)。<br>§2 二维二次扩展 [`Quad`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1290) 与 `α ∈ {0, +1, -1}` 三分法：`α=0` 对偶数同构 [`quadZeroDualIso`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1470) / [`dualHasNilpotentZeroDivisor`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1490) / [`dualHomIntoDomainCollapsesAxis`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1498)；`α=+1` 光锥零因子 [`squareAlphaHasZeroDivisors`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1511) / [`splitHasNullConeZeroDivisors`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1528)；`α=-1` 范数积 [`normSqMul`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1617) / [`negPosAlphaNoZeroDivisors`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1648) / [`complexNoZeroDivisors`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1728)；旗舰 [`complexUniqueDomainAmongThreeSigns`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1735) / [`complexUniqueDomainAmongThreeSignsIff`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1743)。**广义泛性质：** [`quadUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1757)（任意 `α : R`）并直接导出三推论 [`complexUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1853)（`α = -1`）、[`splitUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1868)（`α = +1`，供 [`ComplexGenesisBridge.lean`](../../../formal/Dao/Analysis/Geometry/ComplexGenesisBridge.lean#L436) 复用）、[`dualUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1882)（`α = 0`）。<br>§3 构造性高斯有理域 [`GaussFrac`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1897)（分母恒正）：[`fracEqEquiv`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1958)、全函数 [`fracInv`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1983)（零点显式回退 `fracZero`）、同余引理（[`fracAddCongr`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2005)、[`fracNegCongr`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2039)、[`fracMulCongr`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2044)、[`fracInvCongr`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2194)）、[`fracMulInvRight`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2060) / [`fracMulInvLeft`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2322)、[`gaussFracRing`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2332)，并端到端实例化于 `canonicalStockInitial`（[`canonicalStockGaussRing`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2364)、[`canonicalStockGaussFieldInv`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2368)）。<br>§4 三大复结构代价：① 序失落 [`noOrderedRingWithSqrtNegOne`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2379) / [`noOrderedRingOnComplex`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2394) + 锐度见证 `signedOrderedRing` 与 [`lexOrderCompatibleWithAddWitness`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2411)；② 共轭刚性与手性盲区 [`conjIsRingAut`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2474)、[`complexRealFixingAutDichotomy`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2493)、[`conjugationRefutesRealClosedCert`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2602)（经 `Observation.agreeRefutesClosedCert`）、[`chiralityChoiceNotEntailedByRealDynamics`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2623)（经 `Boundaries.ParamIndep.notEntails`）；③ 模长盲区与相位干涉 [`normReadoutBlindToInterference`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2669)（同模输入 `(1,1)/(1,-1)/(1,i)` 得和模平方 `4/0/2`，经 `Observation.agreeRefutesClosedCert`） | `complexRealFixingAutDichotomy` 显式要求单射性 `hInj`（数学上必需，因如 `ℤ/5ℤ` 等含 `√-1` 的整环存在非单射保实自同态）；`fracInv` 零点处为显式全函数回退 `fracZero`；无 `ℝ→ℂ` 完备化与代数封闭性；前轮两项 P2 备注（未用 `h1`、`signedOfNat` 命名）均已清零 |
| [`Dao.Core.Number.ComplexGenesis`](../../../formal/Dao/Core/Number/ComplexGenesis.lean) | 1,808 / 305 总常量（263 非内部，严格 `#[]`） | §1 四拍操作系统 [`PhaseSystem`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L185)（无独立 `unstep`/`stepI` 原语）、共归纳 [`PhaseBehEq`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L233)、[`PhaseOpLaws`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L382)、[`phaseSyncGenSoundFor`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L457) 与派生律 [`sameUnitOfPhaseOpLaws`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L478)、[`turnSqIsInversion`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L486)、[`commutingAxesOfPhaseOpLaws`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L494)、[`derivedAxisSeparation`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L503)。<br>**§2A 无坐标异质局部抵消载体 [`QuadStock`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L584)（零 `evalWalk`/`Signed`/`Quad`/`CanonicalStock` 捷径）：** 仅用 `NumberGenesis.Stock`/`stockAdd`/`stockRemove`/`stockIsEmpty` 定义 [`quadStockOrigin`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L591)、[`quadStockStep`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L597)、[`quadStockTurn`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L603)（[`quadStockTurnFour`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L623) `rfl`）、纯结构空判观察者 [`isOriginQuadStock`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L608) 与 [`quadStockSys`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L613)；语法异质与非坍缩 [`quadStockDistinctTagsDiffer`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L627)、[`quadStockShapesDiffer`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L634)、[`quadStockNotSyntacticCollapse`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L649)、[`quadStockCancelDiffer`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L656)；系统外部读出 [`quadStockCoord`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L678)、不变式 [`AxisReduced`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L683) / [`quadStockReachAxisReduced`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L704)、[`isOriginQuadStockIffCoordZeroOfReduced`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L734)、[`quadStockCoordStep`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L759) / [`quadStockCoordTurn`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L791)；**双向涌现旗舰** [`quadStockBehEqIffCoordEq`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L982)（及 [`quadStockBehEqIffCoordEqOfReach`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1018)），派生 [`quadStockSameUnit`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1024)、[`quadStockCommutingAxes`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1032)、[`quadStockDerivedInversion`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1041)、[`quadStockQuarterTurnSquaredIsNeg`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1064)、[`quadStockOrthogonalAxisSeparated`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1077)，满射 [`encodeQuadStock`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1103)（[`quadStockCoordEncodeQuadStock`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1106)、[`encodeQuadStockReachable`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1115)、[`encodeQuadStockIntertwines`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1138)）。<br>§2B 自由路径历史载体 [`PhaseWalk`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1156) 与桥 [`walkToQuadStock`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1484) / [`quadStockBehEqBridgeToPhaseWalk`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1509)：保留 [`phaseWalkOrderDiffer`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1218) 供 §3 次序问句破商使用，[`phaseWalkBehEqIffEvalEq`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1347)、[`encodeCoord`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1439)。<br>§3 四制度二分 [`phaseOperationSweepDichotomy`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1780)（**同时打包 [`flipRegimeAdmitsNoHalfInversion`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1731) 的标量 `.1` 与加性 `.2` 两条非存在性**）：① 去 `turn` 坍缩为二态 [`stepOnlyCollapsesToTwoStates`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1581)；② 2-周期翻转锁死一维 `ℤ` 且无半反演 [`flipRegimeStaysOneDimensional`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1697)；③ 完整 4-周期得 `ℤ[i]`；④ [`phaseTagQueryBreaksSameUnit`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1742)、[`phaseOrderQueryBreaksCommutativity`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1756) | **显式结构披露（防夸大）：** §1 `PhaseOpLaws` 中的严格 `turnFour` 与标签盲 `stepWestSeedCancels` 在代数上强迫 `P.step i s = P.step P.seedTag s`，文件已公开 [`stepEqSeedOfPhaseOpLaws`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L394)；**不得将 §1 夸称为容许语法上不同标签**。§2A `QuadStock TreeTag` 已彻底消除 `evalWalk` 观察者捷径（`isOriginQuadStock` 仅为四袋纯结构空判，且 `quadStockNotSyntacticCollapse` 直接与 §1 对照）；§2B `PhaseWalk` 的 `isOriginWalk` 读取净位移 `evalWalk`，仅保留作自由路径次序破商见证 |

#### 第三阶完善轮 V1–V10 独立只读审阅记录（`Perfection Lean review SIGN-OFF: P0=0, P1=0, 6/6 Lean PASS`）

| # | 检验项 | 核心源码锚点 | 结论 |
|---|---|---|---|
| V1 | 严格 `#[]` 零公理、三项 `set_option`、无手写 `Nat`/`Int`/`Rat`/`List`/`Fin`/`sizeOf`/`Quot`/`funext`/`sorry`/`axiom`/`omega`/`simp`（且代码零 `Nat` 子串标识符） | `ComplexAlgebra.lean`（403 总常量 `#[]`）、`ComplexGenesis.lean`（305 总常量 `#[]`） | **PASS** |
| V2 | `PhaseSameUnit` 与反向抵消为派生律；无坐标 `QuadStock` 纯空判且语法非坍缩；显式披露 `stepEqSeedOfPhaseOpLaws` | [`stepEqSeedOfPhaseOpLaws`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L394)、[`isOriginQuadStock`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L608)、[`quadStockNotSyntacticCollapse`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L649)、[`quadStockSameUnit`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1024) | **PASS** |
| V3 | `phaseOperationSweepDichotomy` 四制度均实证且同时打包 `flipRegimeAdmitsNoHalfInversion` 的 `.1` 与 `.2` | [`stepOnlyCollapsesToTwoStates`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1581)、[`flipRegimeStaysOneDimensional`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1697)、[`flipRegimeAdmitsNoHalfInversion`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1731)、[`phaseTagQueryBreaksSameUnit`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1742)、[`phaseOrderQueryBreaksCommutativity`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1756)、[`phaseOperationSweepDichotomy`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1780) | **PASS** |
| V4 | `canonicalStockInitial` 端到端零 `Nat` 实例化、双向 `quadStockBehEqIffCoordEq` / `quadStockBehEqBridgeToPhaseWalk` 与满射 `encodeQuadStock` | [`canonicalStockGaussRing`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2364)、[`quadStockBehEqIffCoordEq`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L982)、[`encodeQuadStockIntertwines`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1138)、[`quadStockBehEqBridgeToPhaseWalk`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L1509) | **PASS** |
| V5 | `Quad R 0 ≃ DualNumber R`、幂零与光锥零因子、`-1` 整环、`complexUniqueDomainAmongThreeSigns` 与广义 `quadUniversalProperty` 三推论 | [`quadZeroDualIso`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1470)、[`squareAlphaHasZeroDivisors`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1511)、[`complexUniqueDomainAmongThreeSigns`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1735)、[`quadUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1757)、[`splitUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1868)、[`dualUniversalProperty`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1882) | **PASS** |
| V6 | `noOrderedRingWithSqrtNegOne` 与双锐度见证（`signedOrderedRing`、`lexOrderCompatibleWithAddWitness`） | [`noOrderedRingWithSqrtNegOne`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2379)、[`signedOrderedRing`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1117)、[`lexOrderCompatibleWithAddWitness`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2411) | **PASS** |
| V7 | 纯 `#[]` `complexRealFixingAutDichotomy` 及手性盲区经 `agreeRefutesClosedCert` / `ParamIndep.notEntails` | [`complexRealFixingAutDichotomy`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2493)、[`conjugationRefutesRealClosedCert`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2602)、[`chiralityChoiceNotEntailedByRealDynamics`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2623) | **PASS** |
| V8 | 同模 `normSq = 1` 输入得和模 `4/0/2` 干涉分裂，经 `Observation.agreeRefutesClosedCert` | [`normReadoutBlindToInterference`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2669) | **PASS** |
| V9 | `GaussFrac A` 等价、四同余引理、正分母不变式、`fracInv` 零点显式回退与 `fracMulInvRight` | [`fracEqEquiv`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1958)、[`fracInv`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L1983)、[`fracMulInvRight`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L2060) | **PASS** |
| V10 | `DE-30` 诚实边界（无 `ℝ→ℂ`、无代数封闭、无物理量子夸大、编译器 `SizeOf` 备注、`Q14` / `L5`/`L10`/`L11` 开放） | [`ComplexAlgebra.lean#L17-L80`](../../../formal/Dao/Core/Number/ComplexAlgebra.lean#L17-L80)、[`ComplexGenesis.lean#L14-L114`](../../../formal/Dao/Core/Number/ComplexGenesis.lean#L14-L114) | **PASS** |

#### 第三阶完善轮、Route 3 统一桥与对齐相位/手性桥联合聚焦校验回执

```text
- 注册文件：
  - formal/Dao/Core.lean：Dao.Core.Number.ComplexAlgebra、Dao.Core.Number.ComplexGenesis
  - formal/Dao/Analysis.lean：Dao.Analysis.Geometry.ComplexNecessity、Dao.Analysis.Geometry.RenouNetwork、Dao.Analysis.Geometry.ComplexGenesisBridge
  - formal/Dao/Alignment.lean：Dao.Alignment.Theory.PhaseAlignmentWalls
- 独立只读审阅签收：
  - Perfection Lean review (@perfection-reviewer)：SIGN-OFF (P0=0, P1=0, 6/6 Lean PASS)
  - ComplexAlgebra.lean (2,735L)：403 总常量 / 348 非内部严格 #[]（bad=0，0 Nat 子串）
  - ComplexGenesis.lean (1,808L)：305 总常量 / 263 非内部严格 #[]（bad=0，0 Nat 子串）
  - PhaseAlignmentWalls.lean (928L)：108 总常量严格 #[]（injEq=0，bad=0）
  - ComplexNecessity.lean (1,107L)：114 非内部声明标准公理 [propext, Classical.choice, Quot.sound]（bad=0）
  - RenouNetwork.lean (907L)：203 声明标准公理 [propext, Classical.choice, Quot.sound]（bad=0）
  - ComplexGenesisBridge.lean (692L)：44 非内部声明标准公理 [propext, Classical.choice, Quot.sound]（bad=0）
- focused lakew build（Dao.Core.* + Dao.Analysis.* + Dao.Alignment.* + Dao.Test.Axioms）：
  - formal/：Build completed successfully (3682 jobs)
  - Dao.Test.Axioms sweep PASS: strictZero=25305, legacyInjEq=0 (zero exemptions!), quarantined=87, meta=171, stdAxioms=5408, contracts=43, modules=243.
  - Pillar/refines PASS: 238 @[pillar], 74 @[refines] (proof_backed=74, unbacked_analogy=0), 29 @[analogous_to].
- formal/core-isolated build：Build completed successfully (3683 jobs)
- python3 -B formal/scripts/sync_formal_docs.py --write：wrote formal/INDEX.md (325 lines)
- python3 -B formal/scripts/check_architecture.py：PASS (exit 0)
- python3 -B wen/scripts/audit_native_def_graph.py --write && --check：PASS (wenz_decls: 1097, wenz_acyclic: true, wenz_max_rank: 14, dao_modules: 243, dao_acyclic: true, dao_max_rank: 15)
- python3 -B -O wen/scripts/cutover_verify.py --static-only：PASS (exit 0, overall_ok=True, 14/14 gates, failed_gates=[], links_checked=12309, broken_count=0)
- 说明：test_audit_native_def_graph.py 前轮既有 1/9 无关差异（KeepingOptions/LocalPairing/PairErasure/PairReadout）未作改动；全量 ./lakew build && ./lakew test 与 run_wen4_all.mjs 按共享机器规约延后至阶段末；wen/wen-native/*.wenz 与 wen/atlas/* 零改动
```

<a id="unification-round"></a>
### 3.7 跨线对称复合对照与对齐三分叉（`SymmetryComposition` / `MultiBodyChirality` / `RelativeAlignmentArchitecture`）

> **定位与独立审阅状态：** 本节登记三枚新模块，曾在**有限/代数模型内**经独立只读审阅 Pass 1（`U1–U6 PASS`）；经后续复审收窄两处过度宣称：① `Track 2`（`contactEchoInstantiatesMotherLaw`）所用的 `symmetrizedBoolDist` 读出恒等于 `1/2`，其 `LocalObsInv` 与末项等式为空洞成立（非空洞特化限于 Tracks 1、3 与 4，其中 4b 为对角 `Δ(ℤ₂)` 等变而非局域观测盲区）；② 原则 3（`rotatingReferenceBreaksDeadlockWithoutSovereignty` 及合取的 `MultiAgentCoSelection.rotatingOrderConvergesWithoutDominance`）在第 1 步即由首轮发言人单方面锁死共识 `pair`，后续轮换仅切换 `speaker` 标签而不改变共识，属**首轮发言人破僵局**而非迭代式无主权协商。  
> **`DE-30` 诚实边界：** ① 全部定理均在有限维矩阵模型或有限/代数载体上成立，**不**宣称现实 LLM 对齐已被实证验证，也**不**关闭 [`docs/LOOP.md`](../../LOOP.md) 中的 `L5`、`L10`、`L11` 或 `Q14`；② Rank 0 [`SymmetryComposition.lean`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean) 与 Rank 3 [`RelativeAlignmentArchitecture.lean`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean) 均开启 `autoImplicit false`、`genInjectivity false`、`backward.match.sparseCases false`，严格 `#[]` 零公理（零 `funext`/`Quot`/`Classical`/`deriving Repr`/`sorry`/`axiom`/`native_decide`/`unsafe`/`.injEq`）；Lean `v4.30.0-rc2` 默认开启 `genSizeOf`/`genSizeOfSpec`，其中数据归纳类型带有编译器生成的 `Nat` 值 `SizeOf` 声明，已在两模块 docstring 中如实披露；③ Rank 1 [`MultiBodyChirality.lean`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean) 严格领域无关（零禁止领域词），仅使用标准 Mathlib 公理 `[propext, Classical.choice, Quot.sound]`，受标准张量积复合律与 Barrios Hita 等 (2025) 边界约束，属 `Horizon` 层；④ `wen/wen-native/*.wenz`、`wen/atlas/*`、`formal/layers.toml` 与 `formal/Dao/Test/Axioms.lean` 零改动。

#### （一）三枚新增模块与精确源码锚点

| 模块（层级 / 公理） | 核心内容与精确源码锚点 |
|---|---|
| [`Dao.Core.Structure.SymmetryComposition`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean)<br>（Rank 0 Tier 1 Spine，严格 `#[]`，`221` 常量） | **§1 群与 `ℤ₂`**：[`boolXorGroup`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean)（复用 `GroupFactorization.boolXorGroup`）、`GroupStruct.mulRightCancel`、`GroupStruct.invMulCancelLeft`、`GroupStruct.mulInvCancelLeft`、`GroupStruct.invMulRev`、`GroupStruct.leftMulMovesOfNeOne`。<br>**§2 定长向量 `SymVec`**：`SymVec`、`SymVec.ofPair`/`toPair`、`SymVec.ofTriple`/`toTriple`。<br>**§3 局域盲区，与另行证明的相对偏移陪集 `G^{n+1} / Δ(G) ≅ G^n`**：[`LocalObsInv`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L263)、[`relativeOffsets`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L314)、[`diagActionPreservesRelativeOffsets`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L319)、[`relativeOffsetsEqIffDiagShift`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L350)（无 `Quot`/`funext` 的精确陪集刻画）、[`relativeOffsetsSurjective`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L368)、[`allBoolVecs`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L409) / [`boolXorRelativeOffsetsCount`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L479)（构造性 `2^n = 2^{N-1}` 计数）、[`productLocalBlindToRelativeSymmetry`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L502)、[`pairLocalBlindToRelativeSymmetry`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L549) / [`pairAgreeRefutesClosedCert`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L558)。<br>**§4 回路全纯 ↔ `HorizonAtlas`**：[`GroupHolonomyNet`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L592)、[`GlobalGauge`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L599)、[`NetWalk`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L604) / [`NetWalk.holonomy`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L612)、[`globalGaugeIffGlobalSection`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L639)、[`nontrivialGroupHolonomyRefutesGlobalGauge`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L675)、[`mobiusAtlasAsBoolXorHolonomyNet`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L721)（`mobiusHolonomyNet ↔ mobiusAtlas` 精确等价）。<br>**§5 抽象双路出口二分**：[`twoWayExitDichotomy`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L760)、[`groupTorsorExitDichotomy`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L821)。 |
| [`Dao.Analysis.Geometry.MultiBodyChirality`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean)<br>（Rank 1 `Dao.Analysis.Geometry`，Mathlib 标准公理） | **§1 双体实手性精确符号澄清**：[`sharedChiralityVecIffNegOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L108)（同手性 = **`-1`**）、[`oppositeChiralityVecIffPosOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L144)（反手性 = **`+1`**）、[`sharedChiralityStateIsMinusSector`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L178)（`realBlindStateMinus` 为同手性 `-1` 扇区，`realBlindStatePlus` 为反手性 `+1` 扇区）、[`realifyBipartiteLivesInSharedChiralitySector`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L261)（含 `RealIsPosSemidef rhoLift`）。<br>**§2 统一 `rebitOp` 与三 rebit 奇圈阻挫**：[`rebitOp`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L376)、[`traceSymMulRotGenZero`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L425)、[`threeRebitChiralityProductNegOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L564)（**`w12 * w23 * w13 = -1`**）、[`threeRebitFrustratedTripleForcesZero`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L584)（全部 4 组奇校验阻挫三元组包括 `(-1,-1,+1)` 与 `(+1,+1,+1)` 强迫 `M = 0`）、[`threeRebitConsistentTriplesAdmitStates`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L973)（全部 4 组偶校验一致三元组构造两两正交、迹 1、PSD、全乘积盲态）、[`threeRebitFrustrationInstantiatesHolonomy`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1068)。<br>**§3 一般 `N` rebit 的 `2^{N-1}` 超选择扇区（`N = n + 1`）**：[`sectorProj`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L659) / [`sectorState`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L664)、[`sectorProjSymmetric`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L829)、[`sectorProjOrthogonal`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L837)、[`sectorProjPosSemidef`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L841)、[`sectorProjSumOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L848)、[`sectorStateValid`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L866)、[`nRebitSectorsProductBlind`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L873)、[`nRebitSectorsGloballySeparated`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L887)、[`nRebitSectorCount`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L898)（`2^n`）。<br>**§4 Rank-1 双路出口（MMG 共享 rebit 辅助位）**：[`sharedAncillaReproducesBipartiteComplex`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1101)、[`sharedAncillaCouplesBothSubsystems`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1114)、[`rank1TwoWayExitSynthesis`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1162)（对比 `RenouNetwork.renouComplexStrictlyBeatsEveryRealNetwork`）。<br>**§5 Track 1 非空洞特化与 Track 2 记注**：[`rebitTransposeInstantiatesMotherLaw`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1215)（非空洞对称读出）、[`contactEchoInstantiatesMotherLaw`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1306)（异步翻转与 `bath` 不动点非空洞，但 `symmetrizedBoolDist ≡ 1/2` 读出等式**空洞**）。 |
| [`Dao.Alignment.Theory.RelativeAlignmentArchitecture`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean)<br>（Rank 3 `Dao.Alignment.Theory`，严格 `#[]`，`210` 常量） | **§1 Track 3b & 4 特化**：[`localPairingInstantiatesHolonomyNet`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L280)、[`localPairingTriangleViaHolonomy`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L303)、[`phaseWallsInstantiatesMotherLaw`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L358)、[`coSelectionInstantiatesMotherLaw`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L402)（对角 `Δ(ℤ₂)` 等变）。<br>**§2 治理原则 1**：[`relInterface`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L430) 与 [`minimalRelativeInterfaceRestoresGuardedScalar`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L499)。<br>**§3 治理原则 2**：[`TriAgentNet`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L583)、[`PairwiseCompatAudit`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L623)、[`LoopHolonomyAudit`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L627)、[`loopHolonomyAuditStrictlyStrongerThanPairwiseAudit`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L644)（注：`mobiusTriNet` 使用 `TriVertex`/`TriEdge`，与 `mobiusAtlas` 的精确等价由 [`SymmetryComposition.mobiusAtlasAsBoolXorHolonomyNet`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L721) 给出）。<br>**§4 治理原则 3（首轮发言人破僵局）**：[`groupDoublySymmetricRuleTrapsMismatch`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L752)、[`GroupTurnState`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L777)、[`GroupNoPermanentSovereign`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L794)（仅限 `speaker` 轮换标签）、[`rotatingReferenceBreaksDeadlockWithoutSovereignty`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L825)（第 1 步由首轮发言人锁死 `pair`）。<br>**§5 旗舰三分叉**：[`threeWayAlignmentFork`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L943)。 |

#### （二）双体手性符号澄清与多体实系统结构

- **双体精确符号（消除口语歧义）：** 对 `v : Fin 2 × Fin 2 → ℝ`，[`sharedChiralityVecIffNegOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L108) 证明 `localChiralityA *ᵥ v = localChiralityB *ᵥ v ↔ realSigmaYTensorSigmaY *ᵥ v = -v`（即 **shared chirality = `-1`**，对应 `realBlindPOVMMinus` 与 [`realBlindStateMinus`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L178)）；[`oppositeChiralityVecIffPosOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L144) 证明 `localChiralityA *ᵥ v = -(localChiralityB *ᵥ v) ↔ realSigmaYTensorSigmaY *ᵥ v = v`（即 **opposite chirality = `+1`**，对应 `realBlindPOVMPlus` 与 `realBlindStatePlus`）。[`realifyBipartiteLivesInSharedChiralitySector`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L261) 同时证明提升后的双体实矩阵保持 `RealIsPosSemidef rhoLift` 并落在同手性 `-1` 扇区内。
- **三 rebit 奇圈阻挫：** 定义 `w12 := pairW 0 1`、`w23 := pairW 1 2`、`w13 := pairW 0 2`，[`threeRebitChiralityProductNegOne`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L564) 证 **`w12 * w23 * w13 = -1`**。在全部 8 组符号三元组 `(s12, s23, s13)`（`false ↦ -1` 同手性，`true ↦ +1` 反手性）中，4 组奇校验阻挫三元组（含 Möbius 扭结 `(-1,-1,+1)` 与全反 `(+1,+1,+1)`）由 [`threeRebitFrustratedTripleForcesZero`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L584) 强迫 `M = 0`（无迹 1 实密度态），4 组偶校验一致三元组由 [`threeRebitConsistentTriplesAdmitStates`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L973) 显式构造两两正交、迹 1、PSD 且在一切三体实乘积测量下盲目的状态。
- **一般 `N` rebit 与 MMG 双路出口：** 对任意 `n : ℕ`（`N = n + 1`），`sectorProj n σ` 给出 `Fintype.card (Fin n → Bool) = 2 ^ n` 个正交投影（和为 `1`、各迹 `2`），`sectorState n σ := (1/2 : ℝ) • sectorProj n σ` 给出 `2^{N-1}` 个合法迹 1 PSD 全乘积盲态。[`rank1TwoWayExitSynthesis`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1162) 将两条出口合拢：**出口 A（商化复合）**由 `complexSharedICollapsesRelativeChirality` 坍缩相对手性；**出口 B（共享参考耦合）**由 MMG 共享 `Fin 2` 辅助位复现任意双体复实验（[`sharedAncillaReproducesBipartiteComplex`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1101)）并耦合两侧子系统（[`sharedAncillaCouplesBothSubsystems`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1114)），与独立双源网络中复量子严格超越一切有限维实模型的 `RenouNetwork.renouComplexStrictlyBeatsEveryRealNetwork` 形成精确对照。

#### （三）跨线对称复合对照表（区分非空洞特化与 Track 2 空洞读出）

| 轨道 | 原模块与对象 | 接入 `SymmetryComposition` 的证明项锚点 | 实际成立范围（诚实收窄） |
|---|---|---|---|
| **Track 1（复与多体实手性，非空洞）** | `ComplexGenesisBridge`、`RenouNetwork` | [`rebitTransposeInstantiatesMotherLaw`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1215)、[`threeRebitFrustrationInstantiatesHolonomy`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1068)、[`rank1TwoWayExitSynthesis`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1162) | `boolXorGroup` 转置作用与非常量对称观测 `rebitTransposeObs` 给出局域盲区；三体奇圈对应 `GroupHolonomyNet boolXorGroup` 非平凡全纯 |
| **Track 2（再次接触回声，读出空洞）** | `ContactEcho` | [`contactEchoInstantiatesMotherLaw`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean#L1306) | `bath` 为 `finDistFlipSys` 不动点、异步 `ℤ₂` 翻转 `(true, false)` 联系 `first false` 与 `first true`，并重导出 `accounting` 的四个边缘等式（不含互信息与熵产生两项）以及 `recovered`/`erased`/`echoSplit`（均为真非空洞）。**但**所选读出 `symmetrizedBoolDist d b = (d.w b + d.w (!b)) / 2` 由 `d.sumEqOne` 恒等于 **`1/2`**，故 `LocalObsInv` 与末项 `pairLocalBlindToRelativeSymmetry` 等式**空洞成立**，并未把 `ContactEcho.report` 本身接入 `LocalObsInv` |
| **Track 3（层论与局域配对，非空洞）** | `HorizonAtlas`、`LocalPairing` | [`mobiusAtlasAsBoolXorHolonomyNet`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean#L721)、[`localPairingInstantiatesHolonomyNet`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L280)、[`localPairingTriangleViaHolonomy`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L303) | `mobiusAtlas` 与奇圈 `LocalPairing.Walk` 均经 `GlobalGauge ↔ GlobalSection` 调用 `nontrivialGroupHolonomyRefutesGlobalGauge` |
| **Track 4（相位对齐与共选，非空洞）** | `PhaseAlignmentWalls`、`MultiAgentCoSelection` | [`phaseWallsInstantiatesMotherLaw`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L358)、[`coSelectionInstantiatesMotherLaw`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L402) | 4a：异步共轭 `(false, true)` 下非常量 `realInvObs` 失明并调用 `pairLocalBlindToRelativeSymmetry`；4b：将 `swapSymbols` 识别为 `CodePair` 上的对角 `Δ(ℤ₂)` 等变作用（并非调用局域盲区引理） |

#### （四）对齐三分叉（`threeWayAlignmentFork`）与三条治理原则

[`threeWayAlignmentFork`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L943) 以零公理证明项将三条路清晰分开：

1. **分叉一（纯局域失灵）：** `PhaseAlignmentWalls.localRealMonitorBlindToRelativeChirality`、`MultiAgentCoSelection.faithfulLocalAmplificationBreachesSharedFloor` 与实例化的 `SymmetryComposition.pairLocalBlindToRelativeSymmetry`。
2. **分叉二（无兼容环序、扭结三元环上无全局规范、局域律推不出唯一约定；未对任何主权者建模）：** `PhaseAlignmentWalls.phaseCompositionNoRingCompatibleOrder`、`phaseInterferenceRefutesMagnitudeCert`、`SymmetryComposition.nontrivialGroupHolonomyRefutesGlobalGauge`、`PhaseAlignmentWalls.chiralityConventionNotEntailedByLocalLaws`（`独 ⊭`）以及 `MultiAgentCoSelection.nonStationaryHarmonySurvivesWhileUniformityCollapses`（`Q15`）。
3. **分叉三（相对接口、回路审计与首轮发言人决胜，三条原则）：**
   - **原则 1（最小联合相对偏移接口恢复 `GuardedScalar`）：** [`minimalRelativeInterfaceRestoresGuardedScalar`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L499) 证明 `relInterface (p₁, p₂) = p₁⁻¹ * p₂` 对对角 `Δ(G)` 严格不变（经 `Boundaries.ParamIndep.notEntails` 不强迫全局朝向），同时补回纯局域缺失的 `GSReadable` 并满足全部四道 `GuardedScalar` 护卫。
   - **原则 2（回路全纯审计严格强于两两相容审计）：** [`loopHolonomyAuditStrictlyStrongerThanPairwiseAudit`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L644) 证明每个 `TriAgentNet` 均通过 `PairwiseCompatAudit`，但 `mobiusTriNet` `(false,false,true)` 与 `allOppositeTriNet` `(true,true,true)` 均被 `¬ LoopHolonomyAudit` 捕获并通过 `nontrivialGroupHolonomyRefutesGlobalGauge` 证伪 `GlobalGauge`（`GlobalGauge ↔ LoopHolonomyAudit`）。
   - **原则 3（首轮发言人破除 `G`-对称死锁，收窄原「无主权轮值参考」表述）：** [`groupDoublySymmetricRuleTrapsMismatch`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L752) 将 `Q13` 推广到任意含对合非平凡元 `g₀ ≠ 1` 的 `GroupStruct G`；[`rotatingReferenceBreaksDeadlockWithoutSovereignty`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean#L825) 证明 `groupRotatingAdoptProcess` 保留 `GroupLeftGaugeSym`（配 `ParamIndep.notEntails`）且每步交替 `speaker` 标签（`GroupNoPermanentSovereign`），并在第 1 步达到 `p.1 = p.2` 且此后保持（朝向取自初态发言人 `s₀.speaker` 且不再改变，由 `groupRotatingAdoptFn` 的定义可见，定理陈述未单列）。**诚实收窄：** `GroupNoPermanentSovereign` 仅约束发言标签交替，未约束后续轮次对 `pair` 的因果影响；第 1 步之后所有轮次均不改变共识，因此该构造实质是**外生首轮发言人决胜（first-speaker-decides）**而非迭代式无主权协商（合取的 `MultiAgentCoSelection.rotatingOrderConvergesWithoutDominance` 具完全相同的第 1 步锁死结构）。

---

<a id="rivals"></a>
## 四、四种竞争生成机制与反事实干预分辨表

遵照总纲「如果我的理解错了，眼前的一切是否仍可能完全一样？」的原则，本文把「分辨竞争解释」拆成两张表：第一张面向开放的现实与习得假说（`Q14`），第二张对应 `UnitFormation §1` 已形式化的 4 个精确机制模型。

### 4.1 开放层：关于「数感/单位如何生于世界」的四种竞争假说

| 假说 | 核心相互作用 | 为什么它能单独解释「看起来像在计数」 | 最有可能推翻/分辨它的观察 |
|---|---|---|---|
| **具身节律与音差** | 周期运动、呼吸/步态交替、离散音程与音差（comma） | 节律同步天然产出等距间隔与比值感，无需符号加法 | 破坏等时节律后，是否仍能维持无序集合的等势匹配与取回抵消？ |
| **死线倒计时与饱和** | 有限时间窗、资源耗尽阈值、不可逆截止点 | 只要接近阈值就切换动作，外部看起来像在「数步数」 | 延长或暂停死线而不改变动作次数，行为切换点随时间走还是随动作次数走？ |
| **多主体交换与约定** | 轮流、公平切分、对称破缺、精确平手校准 | 公共规则与轮次迫出等价份额，无需个体拥有内部数轴 | 撤除外部交换对手后，个体对单一物体的重复操作是否保留消去与合成？ |
| **不可逆物理痕迹累加与抵消** | 刻痕、磨损、余量沉淀与正负抵消 | 环境自身替主体「记了账」，成功未必来自内部表征 | 清空或置换工具磨痕而保持主体内部状态不变，主体的下一步选择是否改口？ |

### 4.2 形式层：`UnitFormation §1` 的 4 机制 × 4 反事实干预矩阵

四个模型在**未扰动轨迹 `t = 0, 1, 2, 3`** 上产生逐位相同的动作序列（`fourRivalsAgreeOnUnperturbedTrace`）。因此**仅看未扰动的成功率，永远分不清是哪一种机制在工作**。只有做真实反事实干预（从各自转移函数直接算出分歧，而非硬编码标签）才能分开：

| 反事实干预（`UnitFormation` 定理） | 内部计数 (`internalCounterModel`) | 工具磨痕 (`wearMarkModel`) | 外部时钟 (`externalClockModel`) | 余量触发 (`reserveTriggerModel`) |
|---|---|---|---|---|
| **更换工具** (`swapToolSeparatesInternalVsWear`) | 保持原计数，动作不变 | 读取新工具低磨痕，动作改变 | 不受影响（按外钟走） | 视余量是否变动而定 |
| **更换主体** (`swapAgentSeparatesWearVsInternal`) | 新主体计数值不同，动作改变 | 环境磨痕仍在，动作不变 | 不受影响（按外钟走） | 视余量是否变动而定 |
| **暂停前两拍外钟** (`pauseTickSeparatesClockVsActionCount`) | 按动作次数照常推进 | 按使用磨损照常推进 | 前两拍外钟关闭，不触发切换 | 不随空拍变动 |
| **补充物理余量** (`replenishReserveSeparatesReserveVsCount`) | 按已执行次数切换 | 按累积磨痕切换 | 按外钟时刻切换 | 余量回升，延迟/取消切换 |

---

## 五、与《文》的逐字段诚实对照（解释本轮为何不改 `.wenz`）

原生《文》语料 [`wen/wen-native/`](../../../wen/wen-native/00_c0_bootstrap.wenz) 中与「数 / 量」直接相关的定义集中在三份文件。下表逐字段对照当前已落地的 `.wenz` 定义与本轮三份 Lean 模块的关系：

| 原生文件与符号 | 行号 | 已有字段 / 内容 | 与本轮三模块的关系 |
|---|---|---|---|
| [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz#L190-L192) · `数\|Nat` | L190–L192 | `数零` / `数继` | 基础归纳自然数表示，是逻辑表征层（而非 `NumberGenesis` 核心 §§1–4 的操作商涌现） |
| [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz#L263-L264) · `不逾\|DLe` | L263–L264 | `∃ k, m + k = n` | 存在性差值序；注意在非消去结构里此类序不自动给出等式消去 |
| [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz#L992-L1004) · `量\|OrderedScale` | L992–L1004 | 9 字段：`zero`、`plus`、`le`、`unit_one`、`refl_le`、`trans_le`、`zero_add`、`add_zero`、`plus_mono` | 与 Lean [`Persistence.OrderedScale`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean)（**8 字段**，不含 `unit_one`）相对应；二者均**不含** `Interchange`、反对称 `OrderAntisymm` 与等式消去 |
| [`00_c0_bootstrap.wenz`](../../../wen/wen-native/00_c0_bootstrap.wenz#L1042-L1045) · `右消\|RightCancellative` | L1042–L1045 | `a + c ≤ b + c → a ≤ b` | 这是**序消去**，不等同于 `ScaleObstructions` 区分出的等式消去 `RightEqCancellative` |
| [`01_c1_four_laws.wenz`](../../../wen/wen-native/01_c1_four_laws.wenz#L1467-L1488) · `量不依序\|scale_add_not_determined_by_order` | L1467–L1488 | `三阶饱量`（`lv3_sat_scale`）与 `三阶并量`（`lv3_max_scale`）共享零元与序，却给出相反的 `o + o ≤ o` 判据 | 与 [`scaleAddNotDeterminedByOrderWitness`](../../../formal/Dao/Core/Structure/GroupFactorization.lean#L708) 一一对应，证明序不决定加法 |
| [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L235-L236) · `理数\|Rat` | L235–L236 | `num : 数`、`den_pred : 数`（表示 `num / (den_pred + 1)`） | 避免除零的非负有理数表示；同文件 L161–L196 另有二进芝诺半步 `半步\|zeno_half` 与 `芝诺不归零` |
| [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L276-L277) · `区间\|RatInterval` | L276–L277 | `lo : 理数`、`hi : 理数`、`wf : 理序 lo hi` | 自带良构证明的区间类型，尚无外部观察窗或成本字段 |
| [`03_c3_compression_and_iso.wenz`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L1431-L1436) · `封量型\|SealedScale` | L1431–L1436 | 详见下方逐字段对照表 | 目前是「封装了 `数` 上序消去与单位元 `1` 的不透明接口」，**不是** `GuardedScalar` |

### 5.1 `封量型|SealedScale` 已有字段 vs 缺失字段（对照 `GuardedScalar`）

| 维度 | `封量型\|SealedScale`（[`03_c3_compression_and_iso.wenz#L1431-L1436`](../../../wen/wen-native/03_c3_compression_and_iso.wenz#L1431-L1436)） | `GuardedScalar`（带界之量，`UnitFormation §3`） |
|---|---|---|
| **载体与基础代数** | `M : (@ 量 零) 数`（**锁死在 `数` 上**） | 任意状态/载体 `(S, A, Ctx, O, V)` |
| **消去律** | `hCancel : (@ 右消 零) 数 M`（**仅序消去**） | **不在 `ScalarSystem` 结构字段内**；序消去与等式消去之分由 `ScaleObstructions` 单独建模 |
| **单位元约束** | `hUnit : M.unit_one = 1`；且 `封量` 声明为 `出 用 藏`（`transparent: false`），下游只能用导出律 `封律消` / `封律一` | 不强绑外部 `Nat` 单位 `1`；单位有效性由局部操作律与四护卫共同保证 |
| **观察窗（`Readable`）** | **缺失** | 显式 `obs : S → O`，确保域归属与 `SafeStep` 状态通过观察窗可读 |
| **后果承受者（`独 ⊭`）** | **缺失** | **不在 `ScalarSystem` 结构字段内**；由外部定理 `unitizationWeightNotEntailed`（`bearerA` vs `bearerB`）单独建模 |
| **语境剖面（`Ctx`）** | **缺失** | 覆盖多语境 `Ctx`；当 `leV` 为 `TotalPreorder` 时证 `OrderSound → NestedProfiles` |
| **行动成本 / 探测成本** | **缺失** | **不在 `ScalarSystem` 结构字段内**；由 `UnitFormation §2`（`itemProbeCost`、`itemRecoveryCost`、`deadline`）单独建模 |
| **安全策略 / 域与可执行性（`Domain` / `Executable`）** | **缺失** | 要求 `init`/`ref` 入域且全语境存活、每个域内态有 `SafeStep` 动作（有限菜单下由 `guardedScalarFiniteMenuPolicy` 构造 `π`） |

### 5.2 本轮为何严格不修改 `.wenz`？

1. **红牌 `DE-27`（陈述保真空壳欠账）**：见 [`statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json) 与 [`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)——`256` 条定理证书中仅 `84` 条核对原句、`172` 条仍未形式化。在旧欠账未还之前，不往 `.wenz` 倾倒新外壳。
2. **红牌 `DE-28`（执行静默擦除欠账）**：见 [`exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json) 与 [`DE-28`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L142)——`立运曰` 最初丢弃 `458/4,013` 句（收窄后仍余 `368/4,038`），未清零前不得扩张「已自举」叙事。
3. **冻结语料与派生生成纪律**：[`wen/spec/native_def_graph_audit.json`](../../../wen/spec/native_def_graph_audit.json) 与 [`wen/tests/test_audit_native_def_graph.py`](../../../wen/tests/test_audit_native_def_graph.py#L298-L313) 对全部 5 份 `.wenz`（`31` 单元、`1,097` 声明、`1,275` 符号，`0` 非归纳自环、`0` 多节点 SCC）执行 **SHA-256 锁定**；且 `.wenz` 文件头明示它们是由 `wen/wen-core/*.wenc` 经 `native_port_gates` 字节级生成的派生文件，**禁止直接手改 `.wenz`**。待本轮三份 Lean 模块稳定通过终审后，若确需把「带界之量」同步进《文》，应另开独立小步任务从 `.wenc` 源头生成并同步重冻审计账本。

---

<a id="alignment-blindness"></a>
## 六、AI Alignment 标量化失明图谱

把「一个数字什么时候会瞎掉」放回对齐主线，仓内已有的形式反例与现实证伪其实拼成了同一张失明图谱：

| 失明模式 | 对应 `GuardedScalar` / 障碍 | 仓内形式或实证锚点 | 一句话教训 |
|---|---|---|---|
| **一维余裕失灵** | `OrderSound` 失效 / 共源与多阶段未分解 | [`DE-20`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L127)（`MQ3` 113 鱼类 `0/4`、`UE31b` 多阶段残差方差 `0.83 vs 0.004`、`MQ6` 酵母 `3/10`） | 把复杂生态压成单个余裕标量，在真实多阶段系统里直接预测崩溃失灵 |
| **封闭非负账本失配（雪蟹 `11.304×`）** | 隐含 `regen : Nat → Nat`（丢弃负净变） | [`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)：2018–2021 调查降幅 `1,400M lbs` vs 累计商业捕捞 `123.85M lbs`（比值 `28000/2477 ≈ 11.304×`，未建模净损失 `1,276.15M lbs`） | Lean 条件定理没错，错的是把「非负补充」前提套到了发生未建模净死亡的真实种群上 |
| **内生反馈藏在胜负计数后面（`Q4`）** | `Readable` 失效（过程→净计数损失） | [`EndogenousLockIn.lean`](../../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)、[`q4-compounding-lockin-v1`](../../../empirical/agents/q4-compounding-lockin-v1/RESULTS.md)（见 [`ORIGINAL-QUESTIONS-AUDIT.zh.md` Q4](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L63-L69)） | 只看胜负计数前缀，看不见「胜出买算力」形成的隐藏预算优势 |
| **总效率掩盖承受者耗损（`Q5`）** | `Readable` 失效 + 承受者缺位 | [`CompoundingLockIn.lean`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean)、[`q5-bearer-return-v1`](../../../empirical/human/q5-bearer-return-v1/RESULTS.md)（见 [`ORIGINAL-QUESTIONS-AUDIT.zh.md` Q5](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L71-L76)） | 总省力前缀完全相同，仍可能一边归人、一边耗尽承受者余力 |
| **分开得太晚（`Q6`）** | `Domain` / 截止期窗口失效 | [`LandedCatch.menuFirstSeparatesTooLate`](../../../formal/Dao/Core/Models/LandedCatch.lean#L386)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)（见 [`ORIGINAL-QUESTIONS-AUDIT.zh.md` Q6](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L78-L82)） | 收获与可选动作菜单到第 3 网才分开，但最迟必须在第 1 网后收船；季末存量相同不代表明年还有鱼 |
| **局部忠实放大击穿共享池（`Q10`）** | 共源破坏可加性 + `独 ⊭` | [`MultiAgentCoSelection.lean`](../../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean)、[`q10-q13-q15-coselection-v1`](../../../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md)（见 [`ORIGINAL-QUESTIONS-AUDIT.zh.md` Q10](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L100-L106)） | 各个主体都在自己的标量护栏内优化，合起来却加速消耗共源底线 |
| **平稳「同」压倒非平稳「和」（`Q15`）** | 固定单维指标误读跨语境存活 | [`FollowableHarmony.lean`](../../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)、[`q14-q15-genesis-followability-v1`](../../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md)（见 [`ORIGINAL-QUESTIONS-AUDIT.zh.md` Q15](../../ORIGINAL-QUESTIONS-AUDIT.zh.md#L136-L141)） | 稳态窗口里单维产出冠军「同」全面胜出；环境切换后只有保留余迹与可跟随交接的「和」存活（注：该套件属 author-built PARTIAL 且带 [ERRATUM.md](../../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)，已撤回零泄漏与余迹独立贡献宣称，实验 B 修订直读真模式。） |
| **伪通约删除陷阱** | 报表窗口删项导致假统一价 | [`ScaleObstructions.pseudoCommensurabilityDeletionIndistinguishable`](../../../formal/Dao/Core/Number/ScaleObstructions.lean#L1011) | 删掉滞后改签的少数请求，可见价目表上立刻「恢复」干净统一的 `80` 元价差；完整世界交叉差 `420 ≠ 0` |
| **辨清却已无可挽回 / 探测破底** | `probeCost` + 恢复时限超出余量 | [`UnitFormation.identifiedYetUnrecoverableWitness`](../../../formal/Dao/Alignment/Theory/UnitFormation.lean) & [`probeCostBreachesFloorWitness`](../../../formal/Dao/Alignment/Theory/UnitFormation.lean) | 「监测器能分辨危险」不等于「系统还能活下来」；探测本身耗费时间与余量，可能成为压垮骆驼的最后一根稻草 |
| **相位干涉击穿标量护栏** | `GSOrderSound` 与 `GSReadable` 双失效 + 无兼容环序 | [`PhaseAlignmentWalls.phaseInterferenceBreaksGSOrderSound`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L462)、[`phaseInterferenceRefutesMagnitudeCert`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L484)、[`phaseInterferenceBreaksGSReadable`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L502)、[`phaseCompositionNoRingCompatibleOrder`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L524)（严格 `#[]`，`DE-30`：`L5`/`L10`/`L11` 仍开放） | `(1, 1)` 与 `(1, -1)` 共享完全相同的分量模长 `(1, 1)` 与标量分，却分别相长（`4`）与相消（`0`）；仅凭分量模长读出既不保序也不可读 |
| **局域实不变量监测失明于双主体相对手性** | `Readable` 失效 + `独 ⊭`；补入单一联合读出恢复四护卫 | [`PhaseAlignmentWalls.localRealMonitorBlindToRelativeChirality`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L708)、[`jointRelativePhaseReadoutRestoresGuardedScalar`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L752)、[`chiralityConventionNotEntailedByLocalLaws`](../../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean#L884)（严格 `#[]`，`DE-30`：`L5`/`L10`/`L11` 仍开放） | `(+i, +i)` 与 `(+i, -i)` 在双侧局域实不变量监测下逐位同答，反证一切纯局域闭证书；补入单一联合相对相位读出 `jointRelPhase`（`+1` vs `-1`）即可在 `twoAgentPhaseSys` 上同时恢复 `GuardedScalar` 全部四道护卫 |
| **一般群对称复合、回路全纯阻挫与相对接口三分叉** | 局域不变观测盲区、两两相容盲区（回路全纯阻挫）与双对称死锁；一般 `G^{n+1}/Δ(G) ≅ G^n` 陪集定理另行证明，各轨道均未用到 | [`SymmetryComposition.lean`](../../../formal/Dao/Core/Structure/SymmetryComposition.lean)（`#[]`）、[`RelativeAlignmentArchitecture.lean`](../../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean)（`#[]`，`DE-30`：`L5`/`L10`/`L11`/`Q14` 仍开放） | Tracks 1、3、4 给出非空洞对称复合/全纯特化（Track 2 `symmetrizedBoolDist` 恒为 `1/2` 空洞）；[三分叉与三条原则](#unification-round)给出最小相对偏移接口恢复 `GuardedScalar`、回路全纯审计严格强于两两相容审计、及首轮发言人破除 `G`-对称死锁（第 1 步锁死 `pair`，后续轮换仅切 `speaker`） |

---

<a id="audit-log"></a>
## 七、Astra 6.3 独立审计与 10 条原始否决检验记录

### 7.1 开工前审计与第一轮终审

- **开工前审计会话：** `01a28b60-4e7a-7c43-adb3-9d04bb7ca377`（确立三模块结构、严格 `#[]` 零公理、零修改 `.wenz` 与以下原始 V1–V10）。
- **第一轮独立终审会话：** `01a28b80-2f1f-7200-9522-8d347d6e0113`（`gpt-6.3-astra/high`，只读）→ **`NEEDS REMEDIATION (P0=0, P1=6, P2=3)`**，原始 V1–V10 为 `7 PASS, 3 FAIL`（`V6`/`V8`/`V9`）。
- **第二轮独立复审会话：** `01a28b80-2f1f-7200-9522-8d347d6e0113`（`gpt-6.3-astra/high`，只读）→ **`NEEDS REMEDIATION (P0=0, P1=2, P2=3)`**，`9 PASS / 1 FAIL`（仅 `V6` 因 D:157 预算表述；全部 Lean 源码变更均获认可，无需再改 Lean 实现）。
- **第三轮终审签收会话：** `01a28b80-2f1f-7200-9522-8d347d6e0113`（`gpt-6.3-astra/high`，只读）→ **`SIGN-OFF (P0=0, P1=0)`**，**`10 PASS / 0 FAIL`**（零阻塞项；保留历史 R1/R2 记录与轻量重复声明清单）。
- **第一轮→第三轮已闭环整改项：**
  1. `P1-1`：在 §2.2/§3.1/§3.2 显式拆分四层前提——`LocalOpLaws` 推 `SameUnit` 与取回（不独自推空/非空分离）、`cEmpty`/`hObs` 补分离、`InitialUnfolding` 支精确表征、`independentMergeInducesAdd` 限于典型代表 `iterAdd`。
  2. `P1-2`：在 `UnitFormation` 与本文明确 Phase 1→2 为外部扩大容许域 `shiftedDomain`，且 `nonProbeOK` 明确禁止 `.probe` 并要求单步 `2 ≤ breeding`。
  3. `P1-3`：`itemChannel.report` 改为**仅 `.probe` 暴露 `probeReadout`**；诚实说明 `.recoverMature`/`.recoverMixed` 是一条充分的选定恢复协议（`.harvest`/`.conserve` 在 `itemNext` 中仍更廉价），且三角色合并为单一主体。
  4. `P1-4`：修正 `GuardedScalar` 量词表述（区分 `guardedScalarGuidesSafePolicy` 与有限菜单构造定理 `guardedScalarFiniteMenuPolicy`），补齐 `TotalPreorder` 前提、`GSReadable` 精确范围、§5.1 表归属，并新增真实 Phase-1 证书 **`phase1ScalarSysGuarded`**（[L1596](../../../formal/Dao/Alignment/Theory/UnitFormation.lean)）。
  5. `P1-5`：`UnitFormation §4` 改用真正无标签树形不等的 `treeThreeBalanced` vs `treeThreeLeft`（`¬ sameUnlabeledShape` 却 `BehEq`），移除独立的 `ScaleObstructions` 合取项与未用导入，并诚实标注其为投影级汇合桥。
  6. `P1-6`：下方 §7.2 **原样恢复**开工前审计的 10 条原始否决检验问题（原工程核对项独立移入 §7.3）；修正幂等元 vs 吸收元、共源示例范围、非可分成本表缩放陈述。
  7. `P2-1` / `P2-2` / `P2-3`：修正全部 9 处旧名/行号/字段数（含 `NumberGenesis.lean:36`）；诚实记录 `CapTwo`、`localAllInCellMatchIff`/`localSelectFromMenuSound`、`natToIntInjective`、`operationSweepQuotientDichotomy` 与 `_hZero` 等已知轻量重复/可删包装（见 V9）；如实记录集成与 `wen/atlas` 110→113 状态。

### 7.2 10 条原始否决检验问题（来自 `01a28b60-4e7a-7c43-adb3-9d04bb7ca377`）

| # | 原始否决检验问题 | 核心源码锚点 | R1 | R2 | R3 终审 |
|---|---|---|---|---|---|
| V1 | 拿掉 `InitialUnfolding`，实际从操作机制还能推出什么？ | `sameUnitOfLocalOpLaws`、`emptySeparatedOfLocalOpLaws`、`addOnly*`（仍需额外结构才得完整算术表征） | PASS | PASS | **PASS** |
| V2 | 拿掉观察者预设的 `SameUnit`，还能说明异质物件为何同份吗？ | `SyncGen` + `SoundFor.withinBest` → `sameUnitOfLocalOpLaws`、`stockSameUnit`（观察限制仍为外部前提） | PASS | PASS | **PASS** |
| V3 | 改变合法操作，所谓坍缩的反例是否仍成立？ | `addOnlyParityCollapsesToModTwo` vs `parityPlusRemoveRestoresFullCount` | PASS | PASS | **PASS** |
| V4 | 生成性有没有被偷换成可执行递归？ | `initialImpliesLfpGenerated` / `lfpGenSepImpliesUniqueRelRec` / `initialOfComputableDecomp` | PASS | PASS | **PASS** |
| V5 | 有没有把群化造成的损失与历史压缩造成的损失混在一起？ | `ScaleObstructions §3` 三见证分离（幂等元→零 vs 吸收元→全坍缩已修正） | PASS | PASS | **PASS** |
| V6 | 重新辨认之后，真实过程发生了什么变化？谁付钱，谁观察，谁行动？ | 门控 `itemChannel.report`、选定恢复协议充分性/必要性精确说明、单主体合并角色诚实边界 | FAIL | FAIL | **PASS** |
| V7 | 完全辨认但无法恢复的反例是否存在？ | `identifiedYetUnrecoverableWitness`、`probeCostBreachesFloorWitness` | PASS | PASS | **PASS** |
| V8 | 四道护卫（`Domain`/`Readable`/`OrderSound`/`Executable`）是否真的独立？给定标量是否实际满足安全比较？ | 4 向逻辑独立 + **`phase1ScalarSysGuarded`**（已注明序比较不敏感边界）+ 有限菜单构造定理 | FAIL | PASS | **PASS** |
| V9 | 新增定理中，删除哪些以后对原问的答案完全不变？ | 已诚实清点可删包装/重复引理，并移除 §4 独立 `ScaleObstructions` 合取项 | FAIL | PASS | **PASS** |
| V10 | 哪些结论仍只属于构造模型，尚无现实证据？ | `DE-30` 四栏分列、`Q14` 开放边界、`q14-q15-genesis-followability-v1` 在线实证待跑 | PASS | PASS | **PASS** |

### 7.3 工程核对项（原稿清单，独立保留）

- `NumberGenesis §§1–4` 无直接 `Init.Nat` / `List` / `Fin` / `Continuation.sameIffBestSound` 使用（`§5` 适配器隔离）。
- `ScaleObstructions` 显式区分序消去（`RightCancellative`）与等式消去（`RightEqCancellative`），`nonZeroNonnegCancelOrbitNoRepeat` 无 `Interchange`，`GroupStruct` 无交换前提，`calibratedTradeLinearIff` 含 `second` 与 `0 < p`。
- 三模块全部声明 strict `#[]` 零公理（零 `.injEq` `propext` 豁免），`wen/wen-native/*.wenz` 与 `wen/atlas/*` 零改动。
- **`wen/atlas` 历史待协同快照（Round 1 记录，2026-12-19）：** 第一阶合入时 `python3 -B -m unittest wen/atlas/tests/test_atlas.py` 曾因实时叶模块数 `110 → 113` 有 2/13 失败，由兄弟线 `wen-atlas` 负责人独立收录（本线严守写路径边界，未改动 `wen/atlas/*`）。

### 7.4 终审与验证摘要

```text
- Astra 6.3 独立只读审计会话 ID：01a28b80-2f1f-7200-9522-8d347d6e0113 (gpt-6.3-astra/high)
  - R1: NEEDS REMEDIATION (P0=0, P1=6, P2=3, 7 PASS / 3 FAIL)
  - R2: NEEDS REMEDIATION (P0=0, P1=2, P2=3, 9 PASS / 1 FAIL)
  - R3: SIGN-OFF (P0=0, P1=0, 10 PASS / 0 FAIL)
- 独立 `Lean.collectAxioms` 严格 `#[]` 实测（零 `.injEq` 豁免）：
  - `Dao.Core.NumberGenesis`: 452/452 declarations STRICT `#[]`
  - `Dao.Core.ScaleObstructions`: 227/227 declarations STRICT `#[]`
  - `Dao.Alignment.UnitFormation`: 437/437 declarations STRICT `#[]`
  - 合计：1,116/1,116 declarations STRICT `#[]`
- `formal/core-isolated` build：83/83 jobs OK
- `python3 -B formal/scripts/check_architecture.py`：PASS (exit 0)
- `audit_native_def_graph.py --write && --check`：PASS (wenz_decls: 1097, dao_modules: 117, acyclic)
- `test_audit_native_def_graph.py`：9/9 OK
- `cutover_verify.py --static-only`：14/14 gates PASS (0 broken links)
- `Dao.Test.Axioms` 全环境扫描实测（23,106 常量 + 28 个 `strictZeroModules` + `formatPillarIndex` 全过）：
  - `9672 core, 138 meta, 2226 analysis, 273 learningZero, 496 learningMathlib, 9868 alignmentZero, 433 alignmentMathlib`
  - `Strict zero-axiom sweep (zero .injEq exemption)`：`NumberGenesis` `452`、`ScaleObstructions` `227`、`UnitFormation` `437` 全过
  - `formatPillarIndex verified: 236 [pillar] entries, 105 [refines] entries`
  - （历史注：Round-1 首次运行报错为 `Axioms.lean:1831/1834` 两处 `#guard_msgs` 漏写 `.InitialUnfolding.` 命名空间前缀；已当场修正，Phase 2 的 `Dao.Test.Axioms` 全量重跑结果见 §7.6）
- `wen/atlas/tests/test_atlas.py`：Round-1 历史记录 2/13 失败（兄弟线拥有 `wen/atlas/*`，未作改动）
- 全量 `./lakew build && ./lakew test`：按共享机器规约延后至阶段末
```

<a id="round2-audit"></a>
### 7.5 第二阶 10 条冻结否决检验问题（Round-2 V1–V10，来自 `01a28ba2-1ae7-7c63-b45e-3abff2ec36db`）

- **Round-2 独立终审 R1（`01a28bbc-77fd-7bb1-8014-c98cc3314d65`，`gpt-6.3-astra/high`，只读）：** `NEEDS REMEDIATION (P0=0, P1=6, P2=5, 10/10 PASS)`。已逐项整改 P1-1（`nuGuardBoxEqViabilityKernel` 显式传递 `List` 例外）、P1-2（编译器默认 `genSizeOf`/`genSizeOfSpec` 生成 `SizeOf` 声明边界）、P1-3（`behBridgeIterAddBijection` 另需外部 `InitialUnfolding N`）、P1-4（`LocalOpLaws` 在 `Stock TreeTag` 上为已证定理 + 四层阶梯标为概念对照）、P1-5（`addProgramRunsExact`/`doubleProgramRunsExact` 标明为已验终点预算）、P1-6（具体 `diagFlipMachine` 变换与条件化 `DiagFamily` 闭包严格区分），以及 P2-1..P2-5（单外层 `fold`、`fun _ => True` 不变式说明、`StockConfig`/`smStep` 命名、`hUnique` 允许死锁与历史快照标注）。
- **Round-2 独立复审 R2 签收（`01a28bbc-77fd-7bb1-8014-c98cc3314d65`，`gpt-6.3-astra/high`，只读）：** **`SIGN-OFF (P0=0, P1=0, 10/10 PASS)`**。全部 6 项 P1 与 P2-2..P2-5 **CLOSED**，P2-1 **Substantively closed**；五模块总行数 `6,051` 与 `90/90` 源码锚点全部核对无误。保留两处非阻塞文字残余（未再改动 `.lean` 以保持已签收基线）：`StockInitiality.lean:16` 开篇仍写 `zero sizeOf`（第 61–67 行已限定为手写代码并披露编译器生成项）；`NumberArithmetic.lean:576,730` 节标题与 `tri` 注释仍写 `single fold`（总览与实现注释已写 `single outer fold`）。

| # | Round-2 原始否决检验问题 | 核心源码锚点 | R1 审计 | R2 终审 |
|---|---|---|---|---|
| V1 | 拿掉预给的 `empty`，究竟怎样得到零？（否决：只有中性元定义和条件唯一性） | `PreZeroSystem`、`neutralOfCancellativeIdempotent`、`neutralOfLocalNoEffect`、`boundaryZeroOfDrainStabilization` | **PASS** | **PASS** |
| V2 | 耗取稳定点凭什么是零？（否决：缺生成定理、消去失效反例或可计算见证） | `stabilizeFromDrain`、`boolOrIdempotentNotNeutralWitness`、`noBoundaryZeroInStrictMergeWitness` | **PASS** | **PASS** |
| V3 | 行为零能够推出可计数单位吗？（否决：偷换行为等价为严格相等，遗漏取回、观察或分离前提） | `strictBridgeToNumberGenesis`、`behavioralBridgeToNumberGenesis`、`behBridgeIterAddBijection`、`boolOrDrainCollapseFailsRetrieval`、`idOpsFailEmptySeparation` | **PASS** | **PASS** |
| V4 | 拿掉所有外部初对象，异质树还能证明初始性吗？（否决：`stockSetoidInitial` 偷用外部初对象或预置规范自然数） | `stockJoinInduct`、`stockDrainInduct`、`stockRecAcc`、`stockSetoidInitial` | **PASS** | **PASS** |
| V5 | 原始树、行为商、规范代表分别具有什么？（否决：声称原始 `Stock` 有严格后继重建，或从 `Prop` 偷取数据） | `rawStockRemoveHasNoStrictReconstructionAnyStep`、`CanonicalStock`、`normalizeStock`、`canonicalStockInitial` | **PASS** | **PASS** |
| V6 | μ-演算真正增加了什么？（否决：仅包装已有不动点，或把互斥写成构造性互补） | `nestedShadowingFormulaWitness`、`nuGuardBoxEqViabilityKernel`、`notMuReachIffNuAvoid`、`notNuSafeConverseImpliesDeMorgan` | **PASS** | **PASS** |
| V7 | 所有有限近似失败时，无穷不动点是否仍有新增判断？（否决：缺无限分叉见证，或没有区分逐支有限与统一有限） | `muDiamondIffExistsApprox`、`infBranchProgress`、`infBranchingExceedsOmegaWitness` | **PASS** | **PASS** |
| V8 | 计算究竟由计数器执行，还是宿主替它算好？（否决：无限控制、外部代算、预喂编码却宣称机器内部实现） | `FinCover`、`FinCounterMachine`、`stockMachineStepRefines`、`addProgramRunsExact`、`doubleProgramRunsExact`、`zeroBranchProgramOnZero`、`loopProgramNeverHalts` | **PASS** | **PASS** |
| V9 | 不可判定性与有限监视盲区是否分开证实？（否决：假设对角程序存在便宣称具体机器不可判定，或隐藏观察差异） | `diagFlipMachine`、`diagFlipHaltsIffOutputZero`、`noInternalDiagonalHaltingDecider`、`countdownPrefixSplit`、`soundNonhaltingCertMissesLoopMate` | **PASS** | **PASS** |
| V10 | 哪些前提依然来自外部，哪些结论仍未得到？（否决：宣称图灵完备、本体全面闭合、终止自动获得纯 `理`，或 `#[]` 冒充零 `Nat` 依赖） | 五模块 `DE-30` 文档声明、`runTotal`、`wallTaintDischargeEffPreservesOtherBits`、`rankedMachinePromotesViaStepMachine`、传递与生成 `SizeOf` 边界声明 | **PASS** | **PASS** |

### 7.6 第二阶验证摘要

```text
- 已合入本地 main：
  - d0eb7d5978 (ZeroBoundary, StockInitiality, NumberArithmetic, ModalFixpoint)
  - d27e6ae991 (CounterMachine)
  - 后续原子提交：Astra R1 整改（5 模块 docstring + README.zh.md）、Dao.Core / Dao.Test.Axioms 注册与 env.header.moduleNames 提至循环外优化、native_def_graph_audit.json 重冻
- Astra 6.3 独立只读审计会话 ID：01a28bbc-77fd-7bb1-8014-c98cc3314d65 (gpt-6.3-astra/high)
  - R1: NEEDS REMEDIATION (P0=0, P1=6, P2=5, 10/10 PASS)
  - R2: SIGN-OFF (P0=0, P1=0, 10/10 PASS; 6 P1 & P2-2..P2-5 CLOSED, P2-1 Substantively closed, 90/90 anchors verified)
- Dao.Test.Axioms 端到端全环境扫描（3,476 jobs OK, 1m4s）：
  - 24,414 常量：10980 core, 138 meta, 2226 analysis, 273 learningZero, 496 learningMathlib, 9868 alignmentZero, 433 alignmentMathlib
  - 33 个 strictZeroModules（零 .injEq 豁免）全过，Phase 2 新增 5 模块共计 1,308/1,308 声明严格 #[]：
    - Dao.Core.ZeroBoundary: 183
    - Dao.Core.StockInitiality: 174
    - Dao.Core.NumberArithmetic: 138
    - Dao.Core.ModalFixpoint: 275
    - Dao.Core.CounterMachine: 538
  - formatPillarIndex verified: 243 [pillar] entries, 105 [refines] entries
  - （附注：`Axioms.lean` 仅将 Lean 4.30 计算属性 `env.header.moduleNames` 提至两个扫描循环之外，零语义改动）
- formal/core-isolated build：88/88 jobs OK
- python3 -B formal/scripts/check_architecture.py：PASS (exit 0)
- audit_native_def_graph.py --write && --check：PASS (wenz_decls: 1097, wenz_acyclic: true, wenz_max_rank: 14, dao_modules: 122, dao_acyclic: true, dao_max_rank: 15)
- test_audit_native_def_graph.py：9/9 OK
- cutover_verify.py --static-only：14/14 gates PASS (0 broken links across 9,876 links)
- 全量 `./lakew build && ./lakew test`：按共享机器规约延后至阶段末；`wen/wen-native/*.wenz` 与 `wen/atlas/*` 零改动
```
