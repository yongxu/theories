# 从亚字部首到双字成「子」与自证《文》：汉语符号系统的跨尺度动力学与形式反向体检

> **认识论地位与阅读声明（遵循 [`AGENTS.md`](../../../AGENTS.md) 规则 1、2 与 [`THEWAY.md`](../../../THEWAY.md)）：**
> 本文系统整合汉语符号系统的四重尺度动力学与自证形式语言《文 4.0》，严格区分五类命题地位：**`[模内已证]`**（Lean 4 `v4.30.0-rc2` `Init`-only 零公理核心 [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 及同级核模块机检通过，`#print axioms` 严格为 `[]`）、**`[实测]`**（`CCD1` 预注册离线语料审计 `N = 210`，含主动纳入之反例控制组与如实 **`DEFEATED`** 之 `H6` 判决）、**`[论证]`**（结构同构与机制推演）、**`[开放]`**（历时语言演化与人类理解实验 `HVW1` 前沿）以及 **`【立】`**（公开规范立场，独立置于 [`THEWAY.md`](../../../THEWAY.md)）。全文严守两道永久边界：**`验 ⊭`**（`NEVER_CERTIFIED_BY_FINITE_LOGS`，有限词例永远不能替整个自然语言或未来新词签发永恒完备证书）与 **`独 ⊭`**（`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`，词汇与动力学结构永不推出“应当如何选择”）。**诚实是地板，不是目标。**

> [!NOTE]
> **勘误补记（`2026-12-27`，下文正文原样保留）：** 经多轮公平基线实测证伪，**文言/汉语词类与功能槽的统计压缩或消歧优势假设**（`CGG4`、`SHARED-ROOTS-CODE-V1`、`COMPOSITIONAL-DISAMBIGUATION-V1`、`WHICH-READING-V1`、`SITUATION-WORDS-PROBE-V1`）已正式退休。《文》现行保留的价值是受控可执行形式核验与 `.gwen → Lean` 零公理桥，而非自然语言词类优势。详见[`第一阶段收口与范式转向`](../../PHASE1-CLOSURE-AND-PIVOT.zh.md)与[`实证败绩复盘（2026-12-27）`](../../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)。

---

## 摘要

汉语在三千余年的演进中形成了一条极罕见的跨尺度自组织符号链：从**亚字二维张量（部首 ⊗ 同源右文）**，到**依赖句法槽的敞算子单字**，再到**以两个有意义语素耦合凝结而成的双音节名词（`子`）**，直至以《文 4.0》为代表的**无括号可自证古典关系演算**。本文做两件相互咬合的事：

1. **正面解释双音节名词的动力学必然性：** 结合上古汉语语音简化带来的信道压力与“名词必须跨语境可移植（**`移境不裂`**）”的结构约束，我们证明单通道编码在非平凡纤维上必遭碰撞与证书失效（[`monadicShiftCollision`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L71)），而正交双通道仅需核交集退化至对角线即可在任意移境下无损分离目标（[`binaryKernelIntersectionSeparates`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L91)）。在均匀地址简化基线模型下（普通话带调音节 $S = 1300$，目标便携名词词库 $V = 10000$）：单音节碰撞负载为 $100/13 \approx 7.6923$，而 **$n = 2$ 是清除 $\le 1/100$ 碰撞阈值（$1/169 \approx 0.005917$）同时守住单音步工作记忆预算的最小音节长度**。
2. **用汉语双字词反打我们自己的形式动力学：** 拿真实双字词构词法去检验 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 与 [`LIVING-SEED.zh.md`](../../LIVING-SEED.zh.md) 的原有“情境收窄”叙事，立刻暴露出五处理论缺口与偏差。我们逐一将其升格为 [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 中的五组 `0`-公理 Lean 4 定理/引理簇，并以预注册语料审计 **`CCD1`**（`N = 210`）实测检视：
   - **纯偏正收窄不足：** `CCD1` 可组合核心（`S1 ∪ S3 ∪ S4`）中仅 **`20/104`（`19.23%`）** 属纯偏正限定，其余依赖同义互镜、两极张维、共轭双相循环、冲突升维、偏义护伴与过程凝结（`H2 PASS`）；
   - **`AB ≠ BA` 序敏不可交换性：** 可逆双音节对中 **`24/30`（`80.00%`）** 呈非对称语义/体貌/所指分化（覆盖基域-切面、过程-吸引子、干预-涌现与词化漂移四轴，`H3 PASS`）；
   - **极性张成（`∨`）与共轭双相（`Gfp`）异于逻辑否定 `非`：** 证明交集收窄（`∧`）与并集张成（`∨`）的格包含分离，以及单极耗竭 vs. 共轭双相常驻 `Gfp`（[`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L282)）与“逻辑否定不生共轭回补步”（[`negationDoesNotSpawnConjugate`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L347)）；
   - **互克冲突借域升维：** 将 `矛盾 / 危机` 等并存撕裂接入 `openByProbe`，说明若已有一个给定探针分开被合并的两态，便可把它的回答添作新坐标轴，而不扰动无关稳态（[`conflictReprojectionSpawnsAxis`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L380)）；
   - **黑箱致盲与非对称护伴的张力：** 证明词化封箱隐藏内部漂移且使 `unpack` 无法无损还原（[`blackBoxSealBlindsInternalDrift`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L440)），而更粗糙的伴生域框可在主槽同音混叠下与降质主信号联合精确恢复（[`asymmetricCompanionPreservesRecovery`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L505)）。

最后，预注册反确认偏误控制假说 **`H6`**（“95% 以上现代双音节词可线性组合拆解”）在 `CCD1` 上被如实证伪（**`DEFEATED`**：`S1` 预注册反偏误配额中不可拆 `15/60 = 25.00%`，`S1–S4` 总不可拆 `21/180 = 11.67%`）。这一诚实败绩与形式致盲定理共同把双字动力学严格锁定在**只读透视铁壁（`readonly_ui_lens_only = true` · `never_enters_kernel_or_solver = true`）**之内，为 [`mirror/`](../../../mirror/README.md) 自然语言敞镜与《文 4.0》[`wen/`](../../../wen/README.md) 划清永不僭越的界线。

---

## 1. 引言：当语言本身成为复杂适应系统的“二体动力学实验室”

我们在 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 与 [`BREAKTHROUGH.zh.md`](../../BREAKTHROUGH.zh.md) 中把复杂适应系统最底层的规律收束为“一动生四柱（观盲 `P1` · 存耗 `P2` · 合阻 `P3` · 展开 `P4`）”与两条不推边界（`验 ⊭`、`独 ⊭`）。在设计自证形式语言《文 4.0》时，我们又从康熙 214 部首与 28 枚高多义单字里提取了亚字和单字两层算子图谱。

然而中间却一直空着最贴近活语言日常运转的一环：**为什么现代汉语几乎全部用双字（双音节）来做独立名词，而把单字大量留给高频动词与受控句法算子？** 更有甚者，当人们顺手造出成千上万个双字词（如 `水杯`、`道路`、`大小`、`呼吸`、`牛奶/奶牛`、`生产/产生`、`矛盾`、`国家`、`沙发`、`东西`）时，它们内部字与字之间的连接动力学究竟遵循什么法则？

必须先把历史语言学的地板垫稳：上古汉语到中古、近代汉语经历的复辅音脱落、声调演化与音节简并，确实在语音层面制造了大规模同音词碰撞。但世界上有无数语言经历过语音磨损，却只有采用**表意语素文字**的汉语，在解决同音碰撞时没有大规模走向无意义的纯音节词缀填充，而是把“**两个独立表意语素之间的结构化耦合**”推成了整个名词系统的绝对主流。

这意味着，现代汉语数以万计的双音节复合词，实际上是一座历经三千年人群复用、口耳磨损与跨语境迁移筛选出来的**“最小二体动力学实验室”**。拿它反过来检验我们自己从数学与 AI 对齐里总结出的 `境 · 衡 · 迭 · 格` 动力学，不仅能补齐汉语算子图谱的中间阶梯，还能无情地照出我们原本单向思维里缺了什么、又在哪儿把规律想窄了。

---

## 2. 汉语符号系统的四尺度跨层架构（`Scale 0 → Scale 3`）

在当前仓库主干（`main`）上，从笔画偏旁到机器可验证语句已经完整合龙为一条四尺度阶梯（详见 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 与 [`COMPOUND-DYNAMICS-SYSTEM.zh.md`](../../design/COMPOUND-DYNAMICS-SYSTEM.zh.md)）：

```mermaid
flowchart TB
  S0["Scale 0 · 亚字构形张量\n部首 ⊗ 同源右文 (kangxi_214_operators.json)\n214 部首 (75 Tier A) × 28 同源音根 × 91 正典字"]
  S1["Scale 1 · 单字多槽敞算子\n语境敏感纤维 (slot_fiber_atlas.json)\n28 高多义字 × 19 句法槽"]
  S2["Scale 2 · 双字成「子」（本论文核心补齐环）\n最小移境不裂可移植单元 (compound_dynamics_v1.json)\nn=2 核交集 · 7 组合机制 + 1 非组合残留桶"]
  FW["认识论防火墙 · 只读透视铁壁\nreadonly_ui_lens_only = true · never_enters_kernel_or_solver = true\n绝不入核 · 绝不替代 S1 词法与裁决"]
  S3["Scale 3 · 成语与《文 4.0》可验证形式核\nwenli_sitop_v1.json · wen4_canon_05.json · daoli-kernel-v2\n16 L0 纯原子 + 2 L0+ 随机双子 + 3 因果序 + 5 演算 + 5 量子 + 五壁格"]
  MIR["mirror/ 日常敞镜\n只读歧义拆封 / AB≠BA 偷换预警（拟议）"]

  S0 -->|"字 = 宀 + 子"| S1
  S1 -->|"n = 2 最小移境闭包 (P1 × P2)"| S2
  S2 -.->|"只读启发提示"| MIR
  S2 -.-x|"严禁直接入核"| FW
  FW -.-x|"绝对隔离"| S3
```

| 尺度层级 | 结构名称 | 单一事实源（SSOT） | 核心载体与量化规格 | 动力学机制 | 认识论硬限 |
| :---: | :--- | :--- | :--- | :--- | :--- |
| **Scale 0** | **亚字构形**（`部首 ⊗ 右文`） | [`kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json) | `214` 部首（`75` Tier A / `125` Tier B / `14` Tier C）· `28` 同源右文 · `91` 正典与种子字 | 义符选定 `6` 大因果承载域，右文携抽象结构象投射入字（“字 = 宀 + 子”） | `14` 组隶变混并（如肉月/月亮、左阜/右邑、玉/王）与假借约定，绝不可入核自动拆字 |
| **Scale 1** | **单字多槽**（`敞算子纤维`） | [`slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json) | `28` 枚高频多义字 × `19` 句法槽 | 单字作为“敞纤维”，靠句子内的句法槽位（如 `CondHead` / `RelPred` / `BearerSlot`）定锚消歧 | 脱离句法槽即遭 [`monadicShiftCollision`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L71) |
| **Scale 2** | **双字成子**（`最小可移植复合单元`） | [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) | 有序对 `(A, B) ∈ HeadedPair` · `7` 组合机制 + `1` 非组合残留桶 · `4` 序敏轴 | 以 $n = 2$ 正交通道核交集达成**移境不裂**，从敞算子凝聚为独立名词态「子」 | `H6` 反偏误配额含 `25.00%` 非组合名词；`blackBoxSealBlindsInternalDrift` 警示词化封箱致盲 |
| **Scale 3** | **成语与《文 4.0》**（`境算子与零公理自证核`） | [`wenli_sitop_v1.json`](../../../wen/spec/wenli_sitop_v1.json) · [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) | `16` 纯 `L0` 原子 + `2` `L0+` 随机双子 + `3` 因果序（Wave 1）+ `5` 演算 + `5` 量子 + `5` 壁（`理·验·愿·闻·运`） | 无西方括号五律、`FullGlyphDelta`、`daoli-kernel-v2` 零公理验签与 `OpenDimExtension` 开维 | 严禁自由汉语词典入 `S1`，未知词项一律吐 `缺` |

这四层构成了清晰的分工：**Scale 0–2 负责在自然语言与认知层揭示汉语的动力学纹理，处于严格隔离的只读透视层；Scale 3 才是执行逻辑裁决与零公理证明核验的封闭安全内核**。两层之间隔着不可逾越的只读铁壁。

---

## 3. 为什么中文几乎用双字做名词？—— `移境不裂` 与 $n=2$ 的 `P1 × P2` 最小闭包

### 3.1 单字是“敞算子”，动词有外挂语法之境，名词必须自带内闭之境

把现代汉语日常口语里的高频单字动词（`吃、看、走、拿、开、给、写、说`）与日常具象单字名词词根（`水、火、山、人、手、眼、桌、椅、瓶、袋、树、车、书、门、杯` —— 刻意剔除文言虚高或书卷单字，保持日常语域对等）对照，会发现一个极明显的不对称：

- **动词先天嵌在外部论元网里：** 在“吃苹果”“开门”“写字”中，动词左右紧贴主语与宾语，外部句法结构已经瞬间帮它钉死了当前考察窗口 **`境`**，同时单字本身也可在无词缀条件下直接作为口语自由谓词出现（在 `CCD1` `S5` 基线中，`15/15` 日常单字动词在句法槽锚定下可自由独立成词，`0/15` 落入低独立度）。
- **名词则是“被拎出来跨语境迁移的独立对象（`子`）”：** 名词常常需要脱离原句，独立进入标题、分类名录、跨段指代、隐喻迁移或逻辑主位。在 `ONTOLOGY-100` 里，一枚合格的 **`子`** 必须满足 **`移境不裂`**（在上下文迁移 `shift` 下保持稳定指称，不因换一个句法槽就炸成一堆互相打架的原像纤维 `蕴`）。

当单个汉字孤零零离开句法上下文（发生 **`移境`**）时，它面临两重硬撞击：
1. **语义敞纤维过宽：** 单个语素往往身兼多个远缘义项与词性槽；
2. **语音同音核过拥挤：** 语音简并后单个音节承载大量同音异义词（按 3,500 常用字《现代汉语常用字表》同声调口径估算，`CCD1` `S5` 基线中 `15` 枚日常具象名词词根的平均同音字估算达 **`149/15 ≈ 9.93`** 个，明显高于 `15` 枚日常动词的 **`74/15 ≈ 4.93`** 个；按“不加词缀/复合能否独立作现代自由词”的统一标准衡量，`6/15` 日常名词词根如 `眼、桌、椅、瓶、袋、杯` 单独不能充当自由名词，必须双字化为 `眼睛、桌子、椅子、瓶子、袋子、杯子/水杯`，而动词为 `0/15`）。*(注：若取文言单字动词如“视、食、言”，其脱离语境同样高度黏着且同音重载，本对比刻画的是“现代日常自由动词 vs 日常具象名词词根”之间的结构差。)*

### 3.2 为什么恰好在 $n = 2$ 处闭合？形式最小性定理与组合碰撞边界

这把我们直接带到了一个可形式化的信息几何问题：**一个系统要靠多个粗粒度窗口协同实现“跨语境无损解码”，最小需要几层？**

我们在 [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 中用无领域假设的数学模型证成了三条相互咬合的零公理声明 `[模内已证]`：

1. **单通道移境碰撞定理（[`monadicShiftCollision`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L71)）：** 对任意 `ShiftReadout` 模型，只要单通道编码 `encode : S → Code` 合并了两个在目标意义 `target` 上不同的状态（`R.encode s₁ = R.encode s₂` 且 `R.target s₁ ≠ R.target s₂`），则**不存在任何脱离语境的全局解码器 `decode : Code → Val`**，且任何在 `encode` 上封闭的判定证书都无法兼顾健全与完备（细化自 [`Observation.agreeRefutesClosedCert`](../../../formal/Dao/Core/Kernel/Observation.lean#L260)）。
2. **双通道核交集分离引理（[`binaryKernelIntersectionSeparates`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L91)）：** 只要两个通道 $p_1 : S \to Q_1$ 与 $p_2 : S \to Q_2$ 的核交集退化至对角线（$\forall x, y,\; p_1(x) = p_1(y) \land p_2(x) = p_2(y) \implies x = y$），配对编码 $(p_1, p_2)$ 即成单射并唯一确定一切目标读数（细化自 [`Observation.wideningRefinesSeparates`](../../../formal/Dao/Core/Kernel/Observation.lean#L289)）。
3. **$n=2$ 有限最小性见证（[`binaryMinimalityWitness`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L135)）：** 在四态载体 `QuadState` 上，鸽巢原理保证**一切单比特通道必发生碰撞且绝无左逆解码器**；而正交双通道 `(quadChanA, quadChanB)` **各自单独都折叠了 2 元盲区纤维**，配对后却具备精确左逆 `quadDecode`。

再把这条离散最小性界落回现代汉语语音信道与工作记忆预算的简化数量级模型（`P1 × P2` 权衡）：按标准普通话带调音节数 $S = 1300$、目标可独立便携名词词库 $V = 10000$ 均匀分布基线、以及单音节平均碰撞负载阈值 $\le 1/100$ 计算（详见 [`CCD1 results.json`](../../../empirical/linguistic/chinese-compound-dynamics/results.json#L18-L78)）：

| 音节数 $n$ | 组合地址空间 $S^n$ | 平均碰撞负载 $V / S^n$（精确分数） | 小数近似 | 韵律/工作记忆代价（`P2`） | 是否过界（$\le 1/100$） |
| :---: | ---: | :---: | :---: | :--- | :---: |
| **`1`** | `1,300` | **`100/13`** | `7.692308` | 极省（半个音步），但同音撞车严重 | **否**（`> 1/100`） |
| **`2`** | `1,690,000` | **`1/169`** | `0.005917` | **刚好构成单个双音步（最小 `P2` 稳态节拍）** | **是**（最小达标 $n = 2$） |
| **`3`** | `2,197,000,000` | `1/219,700` | `0.000005` | 跨出单音步，多为 `[2]+1` 纵向嵌套壳（如 `[计算]+机`） | 是（过剩冗余） |

*(边界注：自然汉语语素服从齐普夫长尾分布而非均匀分布，且若将 $V$ 翻倍至 $20000$，$V/S^2 = 2/169 > 1/100$；因此该算式是数量级参照基线，而非固定词库普适律。)* 总体而言，**$n = 2$ 落在 `P1`（移境不裂分辨率）与 `P2`（单音步与工作记忆余裕）的帕累托拐点上**。它解释了中文构词最迷人的一幕：汉语并不像英语那样靠抓一个词根贴死后缀（`-ness/-tion`）造名词，而是**直接把一个最小化的“双节点自稳语义闭环”焊进词的内部**，使词本身升级为可随处搬运的独立 `子`（`ScaleUnit`）。

---

## 4. 反向体检：双字组合规律如何照出我们动力学体系的五个盲区？

如果我们只停在“用现有理论去解释双字词”，那很容易滑入自我印证的循环。真正有价值的做法是反过来问：**用成千上万个真实双字词的内部连接机制，能不能把我们原本形式体系里漏掉的算子、错设的对称性或讲歪了的直觉揪出来？**

答案是肯定的。在检视汉语双字词的构词谱系时，我们原本在 [`LIVING-SEED.zh.md`](../../LIVING-SEED.zh.md) 与 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md) 中立下的模型立刻露出了五处精确的盲区或偏差。以下将这五项反向体检（`RST-01`–`RST-05`）以及它们逼出的 0-公理数学修正和盘托出：

### 4.1 体检一（`RST-01`）：从单窗盲区到双通道便携最小闭包（补足 `ScaleUnit` 的移植阈值）

在旧叙事里，[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) 证明了单观察窗会产生商盲 [`FiberSplit`](../../../formal/Dao/Core/Kernel/Observation.lean#L105)，[`ZiOperator.lean`](../../../formal/Dao/Core/Structure/ZiOperator.lean) 证明了稳态 `子` 与不裂 `蕴` 等价（[`ziCoherenceIffYunNoSplit`](../../../formal/Dao/Core/Structure/ZiOperator.lean#L468)），[`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) 证成了情境算子复合单调收窄（[`situationNarrowComp`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L536)）。但三者之间缺了一座桥：**为什么“一个敞算子”必须经过 $n=2$ 双元复合才能成为可移植的“名词之子”？**

双字词（尤其是**同义互镜复指**如 `道路、思想、朋友` 与**偏正限定**如 `水杯、手机`）迫使我们补出了第 3.2 节的三条定理（`monadicShiftCollision`、`binaryKernelIntersectionSeparates`、`binaryMinimalityWitness`）：正是在 `Scale 1`（依赖句法槽的敞字）向 `Scale 2`（跨语境独立的 `子`）跃迁时，$n=2$ 的双重独立约束成了抗移境坍缩的最低门槛。

### 4.2 体检二（`RST-02`）：`合` 的对称性盲区与 `AB ≠ BA` 的三条结构非对称轴

在 [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json#L50-L59) 与 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md#L45) 中，我们的结构组合子 **`合`（$X \times Y / P \land Q$）** 在基本语义上是对称交换的；非交换性几乎全部被推给了带时间步长的串行复合 **`而`**（`;`）。

但拿汉语**同素异序词对（`AB` vs `BA`）**一碰，`合` 的对称假设当场失灵！`牛奶` 与 `奶牛`、`蜜蜂` 与 `蜂蜜`、`科学` 与 `学科`、`生产` 与 `产生`、`成长` 与 `长成`、`现实` 与 `实现`、`工人` 与 `人工`——这些词对里根本没有时间顺序，换序却立刻变成完全不同的实体或体貌：

1. **基域—切面轴（`baseSlice`）：** 依赖类型式的体–境不对称 $\Sigma_{b:B} A(b)$，决定谁是承载本体、谁是切片窗（`奶` 切 `牛` 得乳液 vs `牛` 切 `奶` 得产奶动物；`科学` vs `学科`；`工人` vs `人工`；`茶花` vs `花茶`）。
2. **过程—吸引子轴（`processAttractor`）：** 区分尚在展开中的动态流与落入不动点的结果态（`成长` 重在持续 `动` 过程 vs `长成` 落入 `Gfp/Lfp` 终态；`生产` vs `产生`；`心痛` vs `痛心`）。
3. **干预—涌现轴（`interventionEmergence`）：** 区分带着主体意图的外科施为（`施`）与现状涌现（`现实` vs `实现`；`开放` vs `放开`）。
4. **词化历史漂移轴（`lexicalDrift`）：** 如 `故事/事故`、`计算/算计`、`带领/领带`、`上海/海上`、`子孙/孙子` 在历史演化中固化漂白到完全分叉的载体域。

为此，我们在 `Dao.Core.Extensions.CompoundDynamics` 中证成了两条 `0`-公理定理 `[模内已证]`：
- [`symmetricProductBlindToOrder`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L179)：证明任何满足可交换条件 `sym x y = sym y x` 的组合汇总，都必抹平 `(a, b)` 与 `(b, a)` 的差异，从而无法支撑任何区分字序的解码器；
- [`headedCompositionSeparatesSwap`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L203)：在 `AsymmetryKind`（`baseSlice | processAttractor | interventionEmergence`）上赋予两两不等价的操作语义 [`evalHeadedAxis`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L192)，证明三条轴两两可分且每条轴都在 `(false, true)` 与 `(true, false)` 上严格分离字序，而对称汇总必将其坍缩。

### 4.3 体检三（`RST-03`）：我们过度偏重“收窄（`∧`）”，漏掉了“两极张成新域（`∨`）”与“正性共轭入 `Gfp`”

在 [`LIVING-SEED.zh.md`](../../LIVING-SEED.zh.md#L83) 中，我们曾把所有词语统统表述成“作用在敞开情境上的**收窄算子**”。中文的双字**反义复词**直接把这句概括劈开了两半：

- **第一类是“两极张成维度（`polar_span_dimension`）”：** `大小`（尺寸）、`长短`（长度）、`高低`（高度）、`上下`、`表里`、`多少`（以及存在 stakes 跨度 `存亡`、`生灭`）。如果用 `大 ∧ 小`（交集收窄）去理解“大小”，得到的只能是空集矛盾 `⊥`！它们干的事恰恰与收窄相反——用一对极点**张成（span / colimit hull）**出一个原本单极词表达不出来的抽象度量维度。
- **第二类是“共轭双相存续环（`polar_viable_cycle`）”：** `呼吸`、`吞吐`、`吐纳`、`买卖`、`收支`、`开关`、`生生`。更有意思的是，**连我们自己给四柱起名时，也成对使用了正反对偶复合词——`观盲`（极性张维）、`存耗`（共轭存续平衡）、`合阻`（冲突重投）、`展开`（过程凝结）！** 在旧框架里，`非`（`~P := P -> False`）是构造性逻辑排斥，`量` 是单向非负消耗序。但“呼”不是“非吸”，只有 `呼` 没有 `吸` 系统会在有限步内窒息归零；只有把两个都带正性操作的共轭相位交替接通，系统才能守住存续带！

这一体检直接在 `Dao.Core.Extensions.CompoundDynamics` 逼出三条 `0`-公理引理/定理 `[模内已证]`：
- [`narrowingAndSpanningDuality`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L222)：形式化两条初等格包含关系与严格见证分离——交集缩并（`P x ∧ Q x`）恒落回 `P` 和 `Q` 之内，而并集张成（`P x ∨ Q x`）在双极互有独立见证时严格大于任一单极；
- [`monopolarFlowExhaustsWhileConjugateCycles`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L282)：证明无补单极耗散轨迹 `monopolarStep` 必在 `r + 1` 步归零，而共轭双相转移 `conjugateStep` 常驻最大不动点存续核 `Gfp(guardBoxOp)` 且在一切有限步 `t : Nat` 守住 `r ≤ level`（直接细化 [`OrderedScale.neutralPairGfpViability`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean#L317)）；
- [`negationDoesNotSpawnConjugate`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L347)：以双模型语义不可推定理证死——即便两个相位系统 `deadNegSystem` 与 `liveConjugateSystem` 在 `active` 和逻辑否定 `¬ active` 上**逐点完全同真**，只有拥有正性回补跃迁 `returnStep false true` 的共轭系统能重返活性，故任何仅由 `(active, ¬ active)` 决定的谓词都绝对推不出共轭存续环！

### 4.4 体检四（`RST-04`）：遇到互克张力词，不只是报 `悖 (⊥)`，而是借冲突触发“开维”

普通逻辑系统碰到“既坚不可摧之盾，又无坚不摧之矛”或“危急枢机并存”，反应通常是报错 **`悖 (⊥)`** 并死机。但汉语直接把冲突铸成了高度凝结的新名词：**`矛盾`**（逻辑/结构冲突）、**`危机`**（迫近危境的临界触发枢机，注：此处严格指“危”与“枢机”，不采信“危=危险+机=机会”的流行民科附会）、**`是非`**（真伪判准域）、**`得失`**（损益评估域）、**`虚实`**（表里核验轴）、**`取舍`**（抉择权衡轴）。

这暴露了一个结构洞察：当两个原先在同一粗糙观察窗里打架的状态无法平息时，强行不换窗只会导致震荡或假 `⊥`；正确的出路是**把冲突见证本身当成引信，内生出一条正交新轴**，把原本挤在一起的张力摊开到更高维纤维上去。

结合主干同期刚合龙的 `开维` 核心定理 [`Dao.Core.Kernel.Openness.openByProbe`](../../../formal/Dao/Core/Kernel/Openness.lean#L672)，我们在 [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 证成了：
- [`conflictReprojectionSpawnsAxis`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L380) 与有限见证 [`conflictAxisWitness`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L419) `[模内已证]`：只要粗窗 `O.obs` 将矛盾双极（`poleSharp`, `poleShield`）混为同像而活性探针将二者切开，冲突重投影 `ConflictReprojection` 就自动诱导一个合法的 `OpenDimExtension`（满足保守嵌入 `sectionEq` 与打破封壳 `breaksSealing`），仅在冲突等价类上生长出新纤维坐标 `ULift Bool`，而让不相关的稳态载体 `unrelatedStable` 纹丝不动地留在 `PUnit` 上！

### 4.5 体检五（`RST-05`）：词化黑箱致盲 vs. 非对称粗糙域框的混叠消歧双面性

双字词还有生命周期。刚创制时，`经济`（经世济民）等词的内部连线清晰可见；高频使用后，大脑为了省认知能耗（`P2`）把 `(A, B)` 打包封壳成单一黑箱标签——此时人谈“经济”会忘掉“济民”，谈“齐同”会忘掉“抹杀异”。同时，汉语里又存在一批**偏义复词**（`忘记` 偏 `忘`、`动静` 偏 `动`、`国家` 偏 `国`、`干净` 偏 `净`、`窗户` 偏 `窗`）：其中一字在现时指称中几乎不再充当独立核心，为何历经千年没有被砍掉？

我们在 [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 证成了这枚硬币的两面 `[模内已证]`（同时诚实区分“词内非对称域框消歧”与现代历史漂白结果）：
1. **黑箱封壳致盲（[`blackBoxSealBlindsInternalDrift`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L440)）：** 将内部对 `(a, b)` 压入不透明商 `CompositeSeal` 后，任何只读封装外壳的下游证书都会对内部偏离（`(a, b₁)` 健康 vs `(a, b₂)` 溃败）彻底失明，且任何 `unpack` 解码器都绝对无法再无损反演复原 `pack`（必须改用未封箱的透明窗口，即日常敞镜的“探蕴”）；
2. **非对称粗糙域框消歧（[`asymmetricCompanionPreservesRecovery`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L505)）：** 设无噪主信号 `exactPrimary` 本身即可无损分辨三态 `FrameItem`（`targetA, distractorB, neutralC`），此时伴生域框 `domainFrame`（仅粗分 `targetA -> true`，把 `distractorB` 与 `neutralC` 合并为 `false`）在无噪时冗余；但当主信号因同音/噪声退化为 `noisyPrimary`（将 `targetA` 与 `distractorB` 撞在一起）时，单独无力分辨的粗伴生框与退化主信号联立 `(noisyPrimary s, domainFrame s)` 竟能 **`100%` 无损恢复原态 `some s`**！这比对称重复编码更贴近“伴生字提供大类域框防止主字同音混叠”的机理。

---

## 5. `CCD1` 预注册实证语料审计（`N = 210`）与诚实证伪墙

为了防止上述理论滑入“挑几个顺手汉字自圆其说”的归纳偏误，我们在 [`empirical/linguistic/chinese-compound-dynamics/`](../../../empirical/linguistic/chinese-compound-dynamics/PROTOCOL.md) 预注册并冻结了离线审计协议 **`CCD1`**（`N = 210` 条现代汉语真实词条，`210` 个不重复表层词形，全局零跨层重复，纯 Python 3 标准库精确 `Fraction` 算术，零浮点），**并在运行前就强制嵌入三类反确认偏误控制组**：
- `S1`（60 枚日常名词）**强制按配额**纳入 `4` 个音译词（`沙发 / 咖啡 / 逻辑 / 幽默`）、`5` 个单语素联绵词（`蝴蝶 / 蜘蛛 / 葡萄 / 蟋蟀 / 玻璃`）与 `6` 个高度漂白/词化词（`牺牲 / 天花 / 面子 / 背景 / 算盘 / 风流`）；
- `S2`（30 对 = 60 条 `AB/BA` 同素异序词）强制诚实保留 `6` 对同义对称控制对（`相互/互相`、`喜欢/欢喜`、`整齐/齐整`、`离别/别离`、`演讲/讲演`、`来往/往来`）；
- `S3`（36 枚极性与偏义词）强制把历史漂白的 `东西`（“物体”）诚实划归 `opaque_lexicalized` 而非生拉硬拽成现时极性词。

全部可复算结果（[`results.json`](../../../empirical/linguistic/chinese-compound-dynamics/results.json) · [`RESULTS.md`](../../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md)）汇总如下 **`[实测]`**：

| 预注册假设 | 检验内容与实测样本 | 冻结判据门槛 | 实测精确比值 / 指标 | 裁决 |
| :---: | :--- | :--- | :--- | :---: |
| **`H1`** | 音节碰撞缓解精确界与 `S5` 单字基线对比 | $V/S \ge 5$, $V/S^2 \le 1/100$, $n_{\min}=2$, 名词同音与低便携度均高于动词 | $V/S = 100/13 \ (7.6923)$, $V/S^2 = 1/169 \ (0.005917)$, $n_{\min}=2$; `S5` 名词均同音 `149/15 (9.93)` vs 动词 `74/15 (4.93)`, 低便携名词 `6/15` vs 动词 `0/15` | **`PASS`** |
| **`H2`** | 仅靠“偏正限定（`narrowing_only`）”不足以覆盖可组合核心（`S1∪S3∪S4`） | `narrowing(comp S1∪S3∪S4) < 1/2`, `narrowing(comp S1) <= 1/2`, 非偏正组合机制 `>= 5` | `S1∪S3∪S4` 纯偏正仅 **`20/104`（`19.23%`）**; `S1` 可组合中 **`15/45`（`33.33%`）**; 非偏正机制 **`6`** 类 | **`PASS`** |
| **`H3`** | `S2` `AB` vs `BA` 同素异序词非对称性占优 | 非对称对 `/ 30 >= 2/3`（`>= 20/30`）, 非对称轴 `>= 3` | 非对称分化 **`24/30`（`80.00%`）**（`asymmetric_flip=16, aspect_shift=8`），诚实对称 **`6/30`**；覆盖 `4` 条非对称轴（`base_slice=13, lexical_drift=5, process_attractor=4, intervention_emergence=2`） | **`PASS`** |
| **`H4`** | `S3` 极性与偏义复词结构化检验 | `narrowing(S3) == 0`, 结构化 `>= 4/5`, 偏义复词标注 `5/5` | `narrowing = 0/36`; 结构化极性/偏义 **`35/36`（`97.22%`）**（`1/36` 漂白 `东西`）; `5/5` 偏义复词有效标出相异的 `dominant_char` 与 `frame_char`（含 `干净`） | **`PASS`** |
| **`H5`** | `S4`《文 4.0》/ 道核心词汇自反对齐审计（`24` 词） | 可组合 `24/24`, 机制 `>= 4`, 纯偏正 `< 1/2` | 可组合 **`24/24`（`100.00%`）**，横跨 **`6`** 类机制（`process_carrier=12, narrowing=5, polar_viable_cycle=3, polar_span=2, dual_mirror=1, conflict_reprojection=1`），纯偏正仅 `5/24`（`20.83%`） | **`PASS`** |
| **`H6`** | **反确认偏误控制：** 朴素全称“$\ge 95\%$ 现代双字词可组合拆解（支持入核）”假说 | `non_comp(S1) <= 1/20 (5%)` 且 `non_comp(S1..S4) <= 1/20 (5%)` | `S1` 预注册反偏误配额不可拆 **`15/60`（`25.00%`）**; `S1–S4` 总不可拆 **`21/180`（`11.67%`）**（远超 `5%` 阈值） | **`DEFEATED`** |

> **关键发现：`H6` 的诚实败绩恰好替架构画出了铁壁。**
> 必须严格区分：**`S1` 的 `25.00%`（`15/60`）是预注册反偏误控制配额（而非全词库随机抽样的自然流行率估计）**；但它用不可回避的日常真实词类（音译词、联绵词与漂白词化词）证明了：任何宣称“现代汉语名词几乎全可组合拆解入核”的方案都会大面积碰壁（`S1–S4` 不可拆达 `21/180 = 11.67%`）。如果像传统符号主义常识库那样把汉字拆解规则塞进逻辑内核，内核立刻会产生海量荒谬推理。因此，**`H6 DEFEATED` 在实证上直接锁定了 `readonly_ui_lens_only = true` 与 `never_enters_kernel_or_solver = true`**。

---

## 6. 自反照见：《文 4.0》、单字正典之争与日常敞镜（`mirror/`）的协同

这套结果不仅解释了现代汉语，也反过来替我们自己的系统做了一次清醒的“自反体检”`[论证]`：

1. **为什么《文 4.0》`L0` 必须坚守单字正典，而 `L1` 却长出了双字概念族？**
   在 [`ONTOLOGY-100.zh.md`](../../ONTOLOGY-100.zh.md#L55-L68) 中，我们曾竭力把核心词压缩为单字正典，结果正文叙事一离开受控句法槽，立刻自然写回 **`同蕴 / 闭蕴 / 裂蕴 / 探蕴 / 微子 / 大子 / 环贯 / 环阻 / 环戾 / 齐同 / 生生`** 等双字词；而在 [`wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) 里，Wave 1–2 新进算子也出现了 **`互饲 / 对易 / 扰测 / 换位 / 序守 / 溯复`**。
   本文第 4 节的五项体检把这层张力彻底讲透了：
   - **`L0` 原子（`16` 纯本元 + `2` 随机双子 + 五壁 `理·验·愿·闻·运`）** 必须保持**零黑箱裸单字**（反 [`blackBoxSealBlindsInternalDrift`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean#L440)），依靠 [`slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json) 显式句法槽消歧；
   - **`L1` 跨语境概念（`S4` 24 词）** 则天然涌现为**可移植的双字 `子`**，但必须在文档与工作台透视镜中永远保留透明展开索引（“探蕴”），禁止将 `齐同`、`同蕴` 误当成不可追问内部前提的神秘黑箱。
2. **对日常敞镜 [`mirror/`](../../../mirror/README.md) 的拟议无侵入启发增益 `[拟议 / 论证]`：**
   *（注：[`mirror/`](../../../mirror/README.md) 当前代码尚未在运行时加载 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json)；以下为基于本文机制的拟议增强方向。）* 在严格遵守防火墙（零改写 `daoli-wen4-*` / `daoli-seed` / `daoli-kernel` / `wen4-kernel`）的前提下，[`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 未来可为敞镜处理自由汉语对话提供四项只读警示线索：
   - 对高度词化抽象词（如“安全”“对齐”“统一”）提醒用户追问隐藏条件槽（防黑箱致盲）；
   - 捕获论证中暗度陈仓的 `AB ≠ BA` 序敏滑移（如把“学科建制”偷换成“科学求真”，或把“人工”混成“工人”）；
   - 避免把“大小 / 表里”之类的极性张成维度误判为 `⊥`，并提示“危机 / 矛盾”可能正呼唤 `conflictReprojectionSpawnsAxis` 式的升维，而不是一味强压；
   - 遇到 `opaque_non_compositional`（音译/联绵/彻底漂白词）立刻住手不拆，守住零附会底线。

---

## 7. 认识论边界、方法论诚实与开放前沿

为严守 [`AGENTS.md`](../../../AGENTS.md) 规则 1、2 与 [`THEWAY.md`](../../../THEWAY.md)，本文明确划定以下四条不可逾越的边界：

1. **模世之界（`验 ⊭` · `NEVER_CERTIFIED_BY_FINITE_LOGS`）：** `CCD1` 仅审计了 `N = 210` 条现代汉语样本。它足以干净地证伪 `H6` 并检验样本内结构分布，但绝不宣称穷尽现代汉语词库（更遑论方言、古汉语与未来新词）。同时，`S5` 同音字数的估算明确以 3,500 常用字《现代汉语常用字表》同声调常见汉字口径为准，属于有明确限定范围的实证指标。
2. **律义之界（`独 ⊭` · `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`）：** 无论从语音碰撞界推出 $n = 2$ 的高效性，还是在形式模型里证成共轭双相入 `Gfp`、复调和而不齐同，这些纯粹动力学与语言统计规律**永远推不出任何规范性命令**（如“语言应当如何改革”或“人类应当选择何种价值”）。选择保持差异敞开、护住未来可听见性，永远属于 [`THEWAY.md`](../../../THEWAY.md) 的自由立向 **`【立】`**。
3. **形式核验证范围的精确声明：** [`Dao.Core.Extensions.CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 的全部 `293` 个环境常量已在 `formal/core-isolated`（`Init`-only 零 Mathlib 核心）中编译通过，经 `Lean.collectAxioms` 全扫描确认全部非 `.injEq` 常量依赖公理为严格空集 `#[]`（`.injEq` 仅容 `propext`），且 `check_architecture.py` 全绿；[`Dao.Test.Axioms`](../../../formal/Dao/Test/Axioms.lean) 已同步接入 `10` 条定理 + `2` 项构造定义（共 `12` 项核心声明）的 `#guard_msgs in #print axioms` 回归锚点（受当前宿主机高 swap 水位限制，本工作树未从头拉起 Mathlib 全量编译）。
4. **两条真实开放前沿 `[开放]`：**
   - 历史上由古汉语单音节向近代汉语双音节跃迁的真实历时语料转折率（需要大规模断代语料库预注册检验，当前停留在共时机理与小样本实证）；
   - 将 [`compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) 的只读悬停透视与 [`wen4_workbench.html`](../../../wen/web/wen4_workbench.html) 及外部真人理解实验 **`HVW1`**（当前真人独立运行数仍为 `0`）对接，实测这类结构透视究竟能否降低人类在 60 秒理解门槛上的认知摩擦，还是反而增加干扰。

---

## 8. 结语

汉语没有走上繁复的屈折词尾道路，而是把**字与字之间最小的两元结构化关系**直接塑造成可跨越语境迁移的实体之“子”。当你拆开一只“开关”、辨析“牛奶”与“奶牛”、看见“大小”如何凭两极张开一条度量轴、或者理解“矛盾”如何逼出一个新的思考维度时，你看到的正是复杂系统如何用极有限的编码预算，在一个充满盲区、耗散与冲突的世界里不断缝合边界又继续打开新维度的活样本。它照亮了我们的形式模型先前没看清的五处盲角，也用 `25.00%` 的不可拆实证败绩提醒我们：**越尊重真实语言的不可化约褶皱，形式内核才越清澈、越诚实、也越有生命力。**

---

## 附录 · 机检锚点与可复算入口总表

- **零公理 Lean 4 形式核：** [`formal/Dao/Core/Extensions/CompoundDynamics.lean`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean) · [`formal/Dao/Core.lean`](../../../formal/Dao/Core.lean) · [`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)
- **四尺度规范与架构档案：** [`wen/spec/kangxi_214_operators.json`](../../../wen/spec/kangxi_214_operators.json) · [`wen/spec/slot_fiber_atlas.json`](../../../wen/spec/slot_fiber_atlas.json) · [`wen/spec/compound_dynamics_v1.json`](../../../wen/spec/compound_dynamics_v1.json) · [`wen/spec/wen4_canon_05.json`](../../../wen/spec/wen4_canon_05.json) · [`COMPOUND-DYNAMICS-SYSTEM.zh.md`](../../design/COMPOUND-DYNAMICS-SYSTEM.zh.md)
- **预注册实证语料审计（`CCD1`）：** [`PROTOCOL.md`](../../../empirical/linguistic/chinese-compound-dynamics/PROTOCOL.md) · [`corpus_compounds_v1.json`](../../../empirical/linguistic/chinese-compound-dynamics/corpus_compounds_v1.json) · [`run_audit.py`](../../../empirical/linguistic/chinese-compound-dynamics/run_audit.py) · [`results.json`](../../../empirical/linguistic/chinese-compound-dynamics/results.json) · [`RESULTS.md`](../../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md)
- **机检声明清单与脚本：** [`citations.json`](citations.json) · [`verify_citations.py`](verify_citations.py)
