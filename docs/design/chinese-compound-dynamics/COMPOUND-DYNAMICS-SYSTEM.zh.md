# 汉语复合词动力学与跨尺度「子」凝结系统（四尺度阶梯 · `n=2` 最小移境闭包 · 五项反打体检）

> **定位与档案锚点：** 本设计总纲与机器单一事实源 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 严格对齐，并在零公理 Lean 4 模块 [`Dao.Core.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)（`Init`-only、`#[]` 公理）中完成五项核心定理簇的机器核验。全文上承 [`RADICAL-OPERATOR-SYSTEM.zh.md`](../../../history/design-archive/radical-operator-compendium/RADICAL-OPERATOR-SYSTEM.zh.md)（尺度 0：偏旁⊗右文）与 [`slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json)（尺度 1：单字多槽），下接 [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) 与 [`wenli_sitop_v1.json`](../../../wen/spec/wenli_sitop_v1.json)（尺度 3：《文 4》境算子与微核），并与 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 及 [`mirror/README.md`](../../../mirror/README.md) 保持认识论同频。
>
> **三条硬认识论铁壁（遵循 [`AGENTS.md`](../../../AGENTS.md) 规则 1、2 与 [`THEWAY.md`](../../../THEWAY.md)）：**
> 1. **只读透视铁壁（`readonly_ui_lens_only = true` · `never_enters_kernel_or_solver = true`）：** 本体系与 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 仅供前端离线工作台悬停结构透视、教学对照与 [`mirror/`](../../../mirror/README.md) 只读启发提醒使用，**严禁进入 `daoli-wen4-goal`、`daoli-wen4-elab`、`daoli-seed`、`daoli-kernel`、`wen4-kernel` 或 `wen_witness_replay.py` 的词法解析与证明裁决**。
> 2. **诚实非组合残留铁壁（`opaque_non_compositional`）：** 绝不搞民科拆字附会。音译词（`沙发`）、单语素联绵词（`蝴蝶`）与历史彻底漂白固化词（`东西`、`牺牲`）明确划入非组合残留桶，直认不可线性拆解。
> 3. **双不推硬界（`验 ⊭` 与 `独 ⊭`）：** **模世之界 `验 ⊭`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）**——有限词例归纳永远签发不出全语言永恒覆盖证书；**律义之界 `独 ⊭`（`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）**——双极动力学与复调结构推不出任何“应当如何选择”的规范命令。
>
> **陈述地位标注：** `[模内已证]`（Lean 4 `0`-axiom 机检） · `[论证]`（结构同构与语言动力学推演） · `[开放]`（自然语言历时演化的统计边界） · `【立】`（[`THEWAY.md`](../../../THEWAY.md) 规范立场）。

---

## 序章：为什么汉语名词偏偏倾向双音节？

如果只看单字，古典汉语已经凭借“**字 = 宀 + 子**”与“**偏旁 ⊗ 右文**”把单个音节压缩成了极高密度的算子。然而一旦进入现代跨领域交流、高噪口语传播或独立实体称名，**单字几乎总是站不住，必须两两配对凝结为双音节复合词**。

从“算子几何”与四律（`境 · 衡 · 迭 · 格`）的视角看，这绝非偶然的语音凑数，而是**跨尺度「子」（`ScaleUnit`）在移境压力下保持“移境不裂”的最小数学闭包**：

- **单字 = 敞算子 / 多纤维槽（`Open Fiber / Operator`）：** 单个汉字往往自带多条语义原像纤维，必须依赖临近语境或句法槽位（[`slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json) 的 19 个句法槽）才能收束落点；一旦离开特定句法框（即发生**移境 / context shift**），单字在同音碰撞与一词多纤维下立刻暴露读出歧义。
- **双字 = 可移植之「子」（`n = 2` Minimal Context-Portable `Zi`）：** 当两枚具有各自独立纤维剖面的单字按一定向性耦合在一起时，它们的公共核交集 $\ker(p_1) \cap \ker(p_2)$ 急剧收窄至对角线 $\Delta$，从而在无需外部长句语境搀扶的情况下，凝结成一个**自带抗移境定域边界的最小复合“子”**——既有 `P1` 商窗分辨力，又以最小音节成本 `n = 2` 守住 `P2` 通信/工作记忆余裕。

---

## 第一编 · 汉语符号系统的四尺度阶梯（`Scale 0 → Scale 3`）

汉语从笔画部件到可验证逻辑语句，构成一条严整的**四尺度跨层谱系**。前三个尺度共同构成只读认知与日常敞镜透视层，第四尺度则是隔离在防火墙另一侧的纯正交可验证形式核：

```mermaid
flowchart LR
  S0["尺度 0 · 亚字构形\n部首 ⊗ 右文 (kangxi_214_operators.json)\n214 部首 × 28 同源音根"]
  S1["尺度 1 · 单字多槽\n单字敞纤维 (slot_fiber_atlas.json)\n28 高多义字 × 19 句法槽"]
  S2["尺度 2 · 双字成子\n最小可移植复合单元 (compound_dynamics_v1.json)\nn = 2 核交集 · 7 组合机制 + 1 残留桶"]
  AIR["认识论防火墙 · 只读透视铁壁\nreadonly_ui_lens_only = true\nnever_enters_kernel_or_solver = true"]
  S3["尺度 3 · 成语与 文 4 形式核\nwenli_sitop_v1.json & wen4_canon_05.json\n16 L0 纯原子 + FullGlyphDelta + daoli-kernel-v2"]
  MIR["mirror/ 日常敞镜\n只读复合词结构提示与歧义预警"]

  S0 -->|"字 = 宀 + 子"| S1
  S1 -->|"n = 2 跨语境闭包 (P1 × P2)"| S2
  S2 -.->|"只读悬停透视 / 结构提示"| MIR
  S2 -.-x|"严禁直接入核"| AIR
  AIR -.-x|"绝对隔离 daoli-wen4-* / daoli-seed / kernel"| S3
```

| 尺度层级 | 结构名称 | 机器单一事实源（SSOT） | 核心载体单元 | 关键动力学机制 | 认识论硬限 |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **Scale 0** | **亚字构形**（`部首 ⊗ 右文`） | [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json) | 75 Tier A 核心域算子 × 28 同源音根 | 义符选定物理/心智承载域，右文携跨领域结构象 | 14 组隶变混并（如肉月/月亮、左阜/右邑、玉/王）与假借约定 |
| **Scale 1** | **单字多槽**（`敞算子纤维`） | [`slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json) | 28 枚高频多义字 × 19 句法槽 | 一字多纤维，靠句法位置（如 `CondHead` / `RelPred` / `BearerSlot`）消歧 | 脱离句法槽即发生 `monadicShiftCollision`（移境碰撞） |
| **Scale 2** | **双字成子**（`最小可移植单元`） | [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) | 有序对 `(A, B)`（含非交换向性与护伴结构） | 两正交通道核交集 `ker(p₁) ∩ ker(p₂) = Δ` 达成 `移境不裂` | 存在 `opaque_non_compositional` 残留；封箱成黑箱会引发 `blackBoxSealBlindsInternalDrift` |
| **Scale 3** | **成语与《文 4》**（`境算子图谱`） | [`wenli_sitop_v1.json`](../../../wen/spec/wenli_sitop_v1.json) · [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) | `FullGlyphDelta`、`16 L0` 纯原子 + 五壁 `格` | 无西方括号五律、`WallTaint` 与 `daoli-kernel-v2` 零公理验签 | 仅受控《文 4》可入 `S1`；自由汉语复合词绝不冒充 `L0` 公理 |

---

## 第二编 · 为什么名词要双音节：从 `n=1` 移境碰撞到 `n=2` `P1×P2` 最小闭包

### 2.1 `n = 1` 的宿命：`monadicShiftCollision` 与敞纤维困境

在 [`Dao.Core.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 中，我们用一个无领域假设的 `ShiftReadout` 模型刻画了单通道称名的内在困境 `[模内已证]`：

- 若存在一种单通道编码 `encode : S → Code`，只要它把两个在外部目标读数 `target` 上不同的状态 $s_1, s_2$ 压进同一个码字（`R.encode s₁ = R.encode s₂` 且 `R.target s₁ ≠ R.target s₂`），则**不存在任何脱离语境的解码器 `decode : Code → Val` 能正确还原状态**，且任何封闭于 `encode` 等价类的证书都会被当场证伪（`monadicShiftCollision`）。
- 放回汉语单字：**「道」「理」「机」「生」「工」** 本身都是极其多产的纤维束。单独抛出一枚单音节“道”，在“说/路/法/道理/轨道/道士”之间根本无法脱境自持。若要强行用单音节区别万物，就只能无限扩张音位库存或被迫依赖外部长句语境搀扶——前者撞破 `P2` 发音与记忆分辨极限，后者在**移境**（跨句、独立名词化、标题/术语抽取）时即刻崩裂。

### 2.2 `n = 2` 的最小性：`P1 × P2` 联合收束与 `移境不裂`

为什么恰恰在 **$n = 2$** 处就够了，而不必普遍要求三音节、四音节才能成为名词主体？`[模内已证]` + `[论证]`

1. **`P1` 分辨侧（核交集退化至对角线）：** 定理 `binaryKernelIntersectionSeparates` 证明：哪怕通道 $p_1 : S \to Q_1$ 与通道 $p_2 : S \to Q_2$ **各自都带有粗粒化盲区（非平凡原像纤维）**，只要二者的核交集平庸（$\forall x, y,\; p_1(x) = p_1(y) \land p_2(x) = p_2(y) \implies x = y$），联合对 $(p_1(x), p_2(x))$ 就足以在任意移境下无损分离一切目标性质。
2. **`n = 2` 有限见证（`binaryMinimalityWitness`）：** 在 4 态载体 `QuadState = {q00, q01, q10, q11}` 上，鸽巢原理保证**一切单比特通道 `f : QuadState → Bool` 必发生碰撞且绝无左逆解码器**；而正交双通道 `(quadChanA, quadChanB)` 虽各自都折叠了 2 元纤维，配对后却存在精确左逆 `quadDecode`。
3. **`P2` 耗散侧（最小字节/音节预算）：** 在满足 `移境不裂`（上下文迁移时指称稳态不坍缩）的所有长度 $n \ge 1$ 中，$n = 1$ 失明碰撞，$n \ge 3$ 增加冗余传输与记忆负载（仅留给低频专名与修饰短语），唯 **$n = 2$** 落在 **`P1`（商窗分离）与 `P2`（最小耗散编码）的帕累托拐点**上——这正是双字词语得以在汉语史上凝结为稳态「子」的深层信息几何原因。

### 2.3 汉语双字成「子」的 7 种构词动力学机制 + 1 项诚实残留桶

依据 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)，双音节词并非铁板一块，而是由 **7 种可组合动力学机制** 与 **1 项非组合诚实残留桶** 构成：

| # | 机制标识（`id`） | 数学本质与结构式 | Lean 形式锚点（`Dao.Core.CompoundDynamics.*`） | 代表词例 | 主要失真风险 |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 1 | **`narrowing_modifier_head`**<br>偏正限定缩并 | 有向交集 `H(x) ∧ M(x)`，以修饰语 `M` 切分中心语 `H` 的承载纤维 | `narrowingAndSpanningDuality`<br>`binaryKernelIntersectionSeparates`<br>`headedCompositionSeparatesSwap` | `微子` · `大子` · `白马` · `牛奶` · `奶牛` · `齐同` | 交集过窄导致空交或误割裂本质（“白马非马”） |
| 2 | **`dual_mirror_synonym`**<br>同义互镜复指 | 正交双纤维交集 `ker(p₁) ∩ ker(p₂) = Δ`，消除单字移境多义碰撞 | `binaryKernelIntersectionSeparates`<br>`binaryMinimalityWitness`<br>`monadicShiftCollision` | `思想` · `道路` · `朋友` · `法则` | 若两字纤维完全重合不增区分度，则退化为纯粹冗余 |
| 3 | **`polar_span_dimension`**<br>两极张成维度 | 析取包络 `P(x) ∨ Q(x)`，用两极反义对张成高于单极的抽象维度 | `narrowingAndSpanningDuality` | `大小` · `表里` · `上下` · `多少` · `长短` | 若错当成合取 `P ∧ Q`，会把所有极性维度误判为 `⊥` |
| 4 | **`polar_viable_cycle`**<br>共轭双相存续环 | 双相正性互补步 `conjugateStep` 进入 `Gfp(guardBoxOp)`，对抗单极耗竭 | `monopolarFlowExhaustsWhileConjugateCycles`<br>`negationDoesNotSpawnConjugate` | `呼吸` · `代谢` · `往复` · `收放` · `生生` | 把共轭互补简约为逻辑否定 `¬P`，丢失正性回补步 |
| 5 | **`conflict_reprojection`**<br>跨界冲突重投影 | 粗窗同像下存活分裂，经 `openByProbe` 生出新正交轴 | `conflictReprojectionSpawnsAxis`<br>`conflictAxisWitness` | `矛盾` · `危机` · `规矩` · `虚实` · `利弊` | 拒不开新维而在原粗糙窗硬塞，必致震荡或伪报「悖」 |
| 6 | **`asymmetric_companion_frame`**<br>偏义护伴框架 | `(noisyPrimary s, domainFrame s) -> framedDecode = some s`，粗框单独盲，联立消歧 | `asymmetricCompanionPreservesRecovery`<br>`blackBoxSealBlindsInternalDrift` | `国家` · `窗户` · `忘记` · `动静` · `干净` | 护伴字高度漂白后，按字面双义均等拆解即发生误读 |
| 7 | **`process_carrier_condensation`**<br>过程凝结成子 | 不可交换过程流经 `CompositeSeal` 封箱为便携算子单元 | `headedCompositionSeparatesSwap`<br>`blackBoxSealBlindsInternalDrift` | `裂蕴` · `探蕴` · `环贯` · `环戾` · `扰测` · `溯复` · `序守` | 封箱后掩盖内部演化漂移，需拆封改用未封箱窗口 |
| 8 | **`opaque_non_compositional`**<br>非组合残留诚实桶 | 无内部组合算子可溯（音译 / 单语素联绵 / 彻底漂白固化） | `[]`（仅以 `blackBoxSealBlindsInternalDrift` 警示不可强拆） | `沙发`（音译） · `蝴蝶`（联绵） · `东西` · `牺牲`（漂白） | 强行望文生义拆解会陷入伪科学附会（违反规则 2） |

### 2.4 有向序敏复合：`AB ≠ BA` 的三条结构非对称轴

只要复合词不是对称并列集合，字序就携带不可抹平的几何方向性。我们在 `Dao.Core.CompoundDynamics.AsymmetryKind` 中锁定了三条结构非对称轴，并与对称汇总的盲区定理形成对照 `[模内已证]`：

- **`baseSlice`（基域—切面轴）：** 后字定载体基域，前字施切片限定。`牛奶` 落在乳液基域，`奶牛` 落在牲畜基域；`蜜蜂` 是虫，`蜂蜜` 是蜜；`工人` 是能动之「人」，`人工` 是人造之「工」；`科学` 归于求真之「学」，`学科` 归于分门之「科」。
- **`processAttractor`（过程—吸引子轴）：** 区分主动发起之过程流与终态涌现之吸引子。`生产` 指向组织造物的持续工序，`产生` 指向结果从无到有的涌现；`成长` 重在过程，`长成` 落于终态。
- **`interventionEmergence`（干预—涌现轴）：** 区分施动干预与现状涌现。`现实` 指当前实存状态，`实现` 指经主体施为将其落成现实；`开放` 与 `放开` 亦分化体制敞开与直接解除约束之干预。
- **词化漂移与近对称对照（`lexical_drift` / `symmetric`）：** 如 `故事 / 事故` 共时已漂白固化为叙事 vs 意外（归入 `opaque_non_compositional`），而 `互相 / 相互`、`来往 / 往来` 在特定观察窗下近对称共现，不强行编造字序分化。

---

## 第三编 · 反打我方动力学五项体检总账（Reverse Stress-Test Ledger）

这趟研究最锋利的收获，不是“用玄学去包装汉语”，而是**拿汉语复合词的真实构造规律反过来当探针，逼出了我方原有形式动力学模型里的五处盲区与缺口**。五项体检现已全部落入 [`formal/Dao/Core/CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)，`0` 公理机检通过：

```mermaid
flowchart TB
  F1["体检 1 · 单字移境失明 vs 双元最小闭包\nmonadicShiftCollision\nbinaryKernelIntersectionSeparates\nbinaryMinimalityWitness"]
  F2["体检 2 · 对称积 合 看不见 AB ≠ BA\nsymmetricProductBlindToOrder\nheadedCompositionSeparatesSwap"]
  F3["体检 3 · 并集张成 ∨ 与正性共轭环 Gfp\nnarrowingAndSpanningDuality\nmonopolarFlowExhaustsWhileConjugateCycles"]
  F4["体检 4 · 冲突重投影内生新坐标轴\nconflictReprojectionSpawnsAxis\nconflictAxisWitness"]
  F5["体检 5 · 黑箱封存致盲 vs 护伴容错余量\nblackBoxSealBlindsInternalDrift\nasymmetricCompanionPreservesRecovery"]

  F1 -->|"补足 ScaleUnit 最小移植度"| F2
  F2 -->|"分离 合 与有向 HeadedPair"| F3
  F3 -->|"补出张成 ∨ 与共轭 Gfp"| F4
  F4 -->|"打通裂蕴缺到 Σ-开维"| F5
```

| 体检编号 | 汉语复合词逼出的我方盲区 | 形式化修正与结构洞察 | 精确 Lean 定理锚点（`Dao.Core.CompoundDynamics`） | 对我方本体与工程的硬约束 |
| :---: | :--- | :--- | :--- | :--- |
| **RST-01** | **只谈单观察窗 `Observation` 与 `ScaleUnit`，未证“为何单通道必失明而 `n=2` 是最小可移植阈值”** | 证明任何有非平凡纤维的单通道有损编码在跨语境下必碰撞且拒斥封闭证书；两正交通道仅靠核交集平庸即可无损分离，且 4 态载体 `QuadState` 给出最小存在性见证。 | `monadicShiftCollision`<br>`binaryKernelIntersectionSeparates`<br>`binaryMinimalityWitness` | 解释为何单字适合做依赖句法槽的敞算子，而跨语境独立概念（如 `L1` 名词）自发收束为双字 `子`。 |
| **RST-02** | **L0 `合`（`X × Y`）具有对称性，直接套用会抹掉汉语最基本的 `AB ≠ BA` 序敏构造** | 证明一切可交换汇总 `sym x y = sym y x` 必盲于序对调换；在 `AsymmetryKind` 三轴上构造 `HeadedPair` 严格分离 `(false, true)` 与 `(true, false)`。 | `symmetricProductBlindToOrder`<br>`headedCompositionSeparatesSwap` | 严禁把修饰限定或有向过程错用无序积 `合` 表达；句法与词法复合必须显式携带方向与头位。 |
| **RST-03** | **过度强调交集缩并（`∧`），忽略“两极并置张成大载体（`∨`）”与“正性共轭互补入 `Gfp`”** | 证成缩并 `∧` 严小于母集而张成 `∨` 严大于单极的对偶分离定理；并证明单极损耗 `monopolarStep` 必有限步归 `0`，唯共轭双相 `conjugateStep` 常驻 `Gfp`；同时证明纯否定 `¬P` 无法自动生出对偶正性步。 | `narrowingAndSpanningDuality`<br>`monopolarFlowExhaustsWhileConjugateCycles`<br>`negationDoesNotSpawnConjugate` | 把“大小/表里”与“呼吸/代谢/生生”严格区分为张成包络与双相 `Gfp` 环，切勿把对偶两极错读为逻辑矛盾 `⊥` 或静态否定。 |
| **RST-04** | **遇到“矛盾 / 危机”这类互克张力词，朴素逻辑只会报 `悖 (⊥)` 并停机，看不见“冲突即升维”** | 借 `Dao.Core.Openness.openByProbe` 证明：当双极在粗窗 `O.obs` 下合并却在存活测试下分裂时，`conflictReprojectionSpawnsAxis` 自动生成 `OpenDimExtension` 新坐标轴而不扰动无关稳态。 | `conflictReprojectionSpawnsAxis`<br>`conflictAxisWitness` | 打通 `裂蕴缺 → L1 开维蜕壳` 的数学链路：高阶冲突概念本质上是一次内生维度扩张的固化产物。 |
| **RST-05** | **忽视词化黑箱的“双重效应”：一方面封装隐藏内部漂移，另一方面非对称域框护伴提供混叠消歧边界** | 证明不透明商封装 `CompositeSeal` 会使下游 `pack`-closed 证书对内部漂移失明且任何 `unpack` 皆不可无损反转；同时证明更粗糙的非对称伴生域框 `domainFrame` 虽不能单独分离全集，却能在 `noisyPrimary` 发生同音混叠时联合精确恢复 `some s`。 | `blackBoxSealBlindsInternalDrift`<br>`asymmetricCompanionPreservesRecovery` | 揭示单字正典 vs 双字概念之间的权衡：核心公理必须保持透明单字防黑箱致盲，而外部协作与界面表达则受益于受控双字护伴。 |

---

## 第四编 · 对 `ONTOLOGY-100` §1.3 与 `mirror/` 敞镜的自我反思

### 4.1 为什么 `L0` 必须坚持单字正典，而 `L1` 自然长出双字「子」？

结合 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) §1.3 的单字正典原则与本次五项体检的结果，我们可以给出一份毫不牵强的结构化自省 `[论证]`：

1. **`L0`（16 纯原子）为什么绝不采用双字封装？**
   - 根据 **`blackBoxSealBlindsInternalDrift`**：凡把两个内部坐标密封成单一黑箱商，都会让闭合证书看不见内部漂移。`L0` 作为宇宙最小生成基底（`域·映·境·合·分·覆 · 同·非·凡·有 · 动·施·极·量 · 述·愿` 共 16 纯本元），必须保证**每一枚原子都处于最大裸露、零内部隐藏态的状态**，且依靠《文 4》显式句法槽（[`slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json)）消除移境碰撞，绝不把可分解构造提前黑箱化。
2. **`L1` 概念族（`同蕴 / 闭蕴 / 裂蕴 / 探蕴 / 微子 / 大子 / 环贯 / 环戾 / 齐同 / 生生`）为什么自发涌现为双字「子」？**
   - 到了 `L1` 涌现与跨语境讨论层，术语不再一直待在受控句法槽里，而是要跨段落、跨文件、甚至进入日常人机对话中迁移（移境）。
   - 根据 **`binaryKernelIntersectionSeparates`** 与 **`headedCompositionSeparatesSwap`**：
     - **`同蕴` / `闭蕴` / `微子` / `大子` / `齐同`**：属 `narrowing_modifier_head`（`baseSlice`），分别以等价、闭合、尺度或病理性“齐”切分核心纤维 `蕴`、`子`、`同`，离开原句依然不会混淆；
     - **`裂蕴` / `探蕴` / `环贯` / `环戾`**：把过程事件或图册结果有向凝结为便携单元（`process_carrier_condensation`），使其可作为独立“名子”在推理叙述中稳定移植；
     - **`生生`**：通过叠字自迭代提示共轭不竭的复生进程（`polar_viable_cycle`），同时以 `独 ⊭` 守住其作为 [`THEWAY.md`](../../../THEWAY.md) 公开规范立场而非动力学定理的边界；
     - 同样，在 [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) 的 Wave 2 量子算子中，**`扰测`、`溯复`、`序守`、`对易`、`换位`** 以及 Wave 1 的 **`互饲`**，也正是利用双字 `n = 2` 把单字无法独立承载的物理不可交换性（如“非对易测量必带扰动回写”`扰测`）直接刻进了术语壳体里！
   - 与此同时，正因为它们是 **`L1` 双字复合词**，前端与形式化文档必须时刻保留透明展开索引（直指其拆解后的 `L0` 构造锚点），防止读者把 `同蕴`、`齐同` 当成不可拆解的神秘单块黑箱（**反 `blackBoxSealBlindsInternalDrift`**）。

### 4.2 `mirror/`（日常敞镜）如何安全受益于只读复合词线索？`[拟议 / 论证]`

> **实现现状声明：** [`mirror/`](../../../mirror/README.md) 当前代码尚未在运行时加载 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)；以下四项为基于本文机制的**拟议无侵入只读增强路线** `[拟议 / 论证]`。

在 [`mirror/`](../../../mirror/README.md) 未来处理日常自然语言输入（`reflect`、`audit-claim`、`check-action`）时，完全在不触碰内核（不进入 `daoli-wen4-*` / `daoli-seed` / `daoli-kernel` / `wen4-kernel`）的前提下，引入 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 的**只读结构提示**有望带来四类认知护栏增益 `[拟议 / 论证]`：

1. **拆封黑箱固化词（对抗 `blackBoxSealBlindsInternalDrift`）：** 当长文本里频繁用高度封装的复合抽象名词掩盖内部失真（如用“齐同/统一”“安全保证”打包掩盖“未验前提”），敞镜可提示用户做一次 `探蕴` 展开，问清“哪一槽被封住了？”。
2. **捕捉 `AB ≠ BA` 概念偷换（对抗 `symmetricProductBlindToOrder`）：** 当论证暗中把“人工”滑成“工人”、把“生产”偷换成“产生”、或把“学科建制”等同于“科学求真”时，利用结构非对称轴提示序敏漂移风险。
3. **辨别极性张成 vs 假矛盾（依托 `narrowingAndSpanningDuality` 与 `conflictReprojectionSpawnsAxis`）：** 区分“既大又小”的错误合取解读与“大小维度”的合法张成；在遇到“危机”（危急枢机）或“矛盾”等冲突复合概念时，提示“是否需要开出一个新评估维度”，而不是草率报死。
4. **严守非组合与防过拟合底线：** 对 `opaque_non_compositional` 词例（音译、联绵、彻底漂白词）绝不触发拆字提示；一切提示严格标为只读启发线索（`[S2]` / `readonly_ui_lens_only`），永不越权修改逻辑判定或篡改四壁 `WallTaint`。

---

## 附录 · 机器单一事实源与机检索引

- **机器单一事实源：** [`wen/spec/compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)（`schema_version: "wen-compound-dynamics-v1"`，零浮点、零宿主机路径、`readonly_ui_lens_only: true`、`never_enters_kernel_or_solver: true`）
- **Lean 4 零公理形式核：** [`formal/Dao/Core/CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)（`Init`-only、`#[]` 公理，覆盖 `RST-01` 至 `RST-05` 全部 10+ 条核心定理与有限见证）
- **规范校验入口：** `python3 -B -O wen/spec/verify_wen4_spec.py`（核验全 `wen/spec/` 目录零宿主机路径泄露与全部 JSON 语法及核心契约完整）
