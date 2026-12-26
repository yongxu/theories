# 独立审阅（Claude Opus 5.5 High）：原生《文》蓝图的第一性原理极简、运营现实与反「过家家」红队

> **审阅对象：** [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md)（六器官蓝图与四阶段建造顺序），对照 [`07`](07-adversarial-critique.zh.md)、[`08`](08-slice2-admission-test.zh.md)、[`09`](09-slice3-blind-guardrail-test.zh.md)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md)、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md)、[`AGENTS.md`](../../../AGENTS.md) 与红牌登记簿 [`DE-01..DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)。
> **独立性：** 未读 `review-neon` / `review-carbon` / `review-astra`。只读审阅：未建 `.lean`、未改代码与其他文档、未跑构建或测试、未 `git add/commit`。
> **每句的地位：** 〔已核〕本轮打开源码或数据文件核对过；〔读〕读文档得来、未逐条复核；〔论〕论证，未试；〔未定〕留给 Ren 或协调者。
> **红线：** [`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)、[`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131)、[`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)–[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)。

---

## 0. 一页结论

1. **六个器官里有两个不是器官。** 在受控入口里，器官二（串行上下文动力学）的绝大部分已经在 `KERNEL-0` 的演算里（`Lam`/`Let`/藏定义/步进机），剩下的部分属于 `mirror/` 的检查清单。器官四（同步与决前探针）是 `ONE-WEN` §6「说的另一半」再加一次设定集合求差。蓝图称「严格只需要六个不可约器官」，但没有给出不可约性的见证，这违反了总纲「称完备时，给出范围和相应的穷尽或充要性证明」。可以收成 **3+1**：核、读者（证/懂/说，含分裂、验路、期限）、**应用–回执账本（唯一真正新的器官）**、敞镜。
2. **器官五按原文写法挡不住它要挡的那一案。** `EBS-SNOW-CRAB-V1` 里失效的前提是 `regen : Nat → Nat` 这个**载体类型的选择**，不是一条设定。`MultiSeasonRegen` 是 0 公理的，依赖锥为空，「依赖锥里含经验设定就降级」因此什么也找不到，`S3-ADV-04` 在原生《文》里会原样重演。〔已核〕修法：把「把一条纯律用到一个现实处境」做成一等的**应用记录**，回执挂在其中的**桥设定**上，不挂在定理上。
3. **回执不是布尔值。** 未跑、区间跨过阈值、越过阈值、阈值内，这四种结局应当对应桥设定上的 `未 / 缺 / 悖 / 验(带有效窗)`。结论本身不因桥被驳而变成「缺」，而是失去支撑，变成 `未`。蓝图把这两层混在了一起。另外，「可重跑」不等于「忠实」：`S3-ADV-11/12` 的确定性回执全部通过，论断照样越界〔已核〕。这是 `DE-27` 在回执层的重演。
4. **最难的问题，诚实的答法是：**机器只做登记、反向依赖、`解字` 检查和退场记账；`开维` 由人或 AI 提出（AI 一律标 `闻` 与提议者），必须预注册一项自己可能失败的检验，并且默认动作是**退掉这次应用**，而不是开维。不设这层约束，`开维` 就会变成新的万能逃生舱（托勒密式「本轮」，epicycle），相当于新的 `prose_normative_s3`。
5. **最锋利的 v0.1：**不建新核、不建新语法、不做器官二。在现有底座上只建应用–回执账本，跑三件真实案例：`EBS-SNOW-CRAB-V1`（前提失效）、`daoli-cgg` 的 `prose_normative_s3` 吞词（`解字`）、`DE-18` 撤回后又落提交的 `S3-ADV-13`（`退` 的跨会话传播）。每案都预注册杀条件，并对照「人工备忘录 + grep」这条笨基线。`凝结` 在 v0.1 里**明确不测**。
6. **最大的战略错误：**绿地重写、内核先行。Stage 0 的双核纯化和 Stage 1 的新串行语法排在唯一与 Alignment 直接相关的器官（回执）之前，结果是第 7 个《文》出生，旧的六个没有带着账目退场。这正好叠中 `DE-14`（元过家家）、`DE-32`（无清单大清仓）和 `DE-33`（无汇合并行）。

---

## 1. 先回原问：哪一个器官会改变谁在不可逆处之前的选择？

蓝图第 29 行自己把《文》不可替代的本领限定为：**诚实显影「缺什么前提、立在哪些设定上、哪里会分裂」**（[`10#L29`](10-conclusions-and-native-wen.zh.md#L29)）。总纲给 Alignment 的原问是：一种越来越成功的做法消耗了自己赖以成功的条件时，人和 AI 能否在还来得及时看见并改道。

所以本审阅用一把尺子量每个器官：**去掉它，有没有一次真实的、发生在不可逆落刀之前的选择会因此变坏？**说不出这样的选择，器官就不是地基，只是装饰。

---

## 2. 极简性审查：六个器官里有多少是新的

### 2.1 逐器官对照

| 器官 | 已经在哪里设计过 | 真正新增的剩余 | 判定 |
|---|---|---|---|
| 一 · 极小受信核 | [`KERNEL-0`](../wen-unification/KERNEL-0.zh.md) 全文 | 无（照搬） | **保留**，但 v0.1 用不上（§5） |
| 二 · 串行上下文动力学 | 见 §2.2：`ScopedCharts` 即 `Lam`/`Let`；有损闭面即藏定义的「面」；`Cut` 即 [`KERNEL-0` §3](../wen-unification/KERNEL-0.zh.md#L145) 的步进机加宿主运行记录（一条 `验`）；`Prior₀` 即境/望远镜加导入的面集合；`CoverSite` 共指即 [`ONE-WEN` §4.5](../wen-unification/ONE-WEN.zh.md#L104) 附表里「每个其/之/此绑到谁」 | ①对将要用于不可逆动作的论断，声明**已登记敏感维**（即 `Alt`）；②动作记录里的 `Cut` 字段 | **撤销为层**：①并入读者的「说」，②并入敞镜的动作门 |
| 三 · 活皮与证/懂/说 | [`ONE-WEN` §5–6](../wen-unification/ONE-WEN.zh.md#L119)；原型已在 [`daoli-wen-dong`](../../../wen/crates/daoli-wen-dong/src/speak.rs)（`speak.rs`、`recognize.rs`、`telescope.rs`、`situation.rs`）〔已核：文件存在〕 | 无 | **保留** |
| 四 · 同步与决前探针 | 先验握手 = 两方精确设定集合求差（[`KERNEL-0` §2.5](../wen-unification/KERNEL-0.zh.md#L105) 白得）；探针 = [`ONE-WEN` §6「说的另一半」](../wen-unification/ONE-WEN.zh.md#L171)：`缺` 由搜索产出、给验路、期限 | 无 | **撤销为器官**：是读者上的两条查询 |
| 五 · 现实回执与演化回来 | 无现成设计 | 应用记录、桥设定、回执状态、反向依赖、落刀后通知 | **唯一真正新的器官**，但按原文写法会失效（§3） |
| 六 · `S2` 敞镜 | [`mirror/`](../../../mirror/legacy/mirror_core.py) 现役 | 吸收器官二的「四元组缺项检查清单」 | **保留** |

### 2.2 器官二：把开放文本的需求偷运进了受控语言

器官二的必要性有两个来源，两处借用都越过了已经立下的边界：

- **数学来源。** [`ablationStep`](../../../formal/Dao/Core/Communication/SerialStream.lean#L52-L53) 的定义是 `xor cover (xor prior (xor alt s))`〔已核〕。三个键「任删其一即丧失分辨力」是**写进定义里的**。这条定理真正一般的内容是 [`bareStreamExactIffKeyIndep`](../../../formal/Dao/Core/Communication/SerialStream.lean#L33-L36)：步进函数依赖哪个键，就必须提供哪个键。这条引理正确，但不能分辨 `Cover`、`Prior₀`、`Alt` 三者（它们只是三个 xor 比特的名字），更推不出「受控《文》必须把它们一等内置」。这离 [`DE-10`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L94)（把要解释的能力写进定义）只差一步。
- **经验来源。** `B1/B3/B4` 与切片 2 的 `24/24` 都来自**开放古汉语**，而切片 2 的结论恰恰是对开放古汉语 `STOP`，退回「显式声明 `境/器/者`、`Cover`、`Prior₀`、`Alt`」的受控窄入口（[`08#L138`](08-slice2-admission-test.zh.md#L138)）。在一个作者必须显式断句、显式导入、显式绑定回指的入口里，`Cover` 的歧义按构造已不存在，`Prior₀` 就是导入的面集合。四元组仍然有用，但它是敞镜对**自由文本**提问的清单，不是受控语言的语法层。

更直接的冲突是：Stage 1 要「设计原生受控表层语法……把四元组显式键控……做进同一份结构」（[`10#L112-L114`](10-conclusions-and-native-wen.zh.md#L112-L114)），而 `ONE-WEN` 明列「**现在不要做的：立境/退境的新表层语法**」（[`ONE-WEN#L115`](../wen-unification/ONE-WEN.zh.md#L115)）。蓝图没有给出推翻那一条的新证据。

> **能推翻本节的观察：**在 `ONE-WEN` 第 2 步的真实受控句子上，作者确实写不出显式回指与断句（ONE-WEN 自己在 [`L298`](../wen-unification/ONE-WEN.zh.md#L298) 把这列为「最难的地方」）。如果那样，器官二会以「受控回指消解器」的窄形态回来，但仍然不是一整层。

### 2.3 其他通胀点

- 「严格只需要以下六个不可约器官——不多一个装饰，不少一块地基」（[`10#L40`](10-conclusions-and-native-wen.zh.md#L40)）：既没有分母，也没有不可约见证。按 [`DE-30`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L144) 的精神，应改为「当前候选分解」。
- 「约占 `KERNEL-0` 80%」（[`10#L94`](10-conclusions-and-native-wen.zh.md#L94)）：原文是 Neon 读码后的**估计**（[`KERNEL-0#L117`](../wen-unification/KERNEL-0.zh.md#L117)），蓝图转述时丢掉了这个标记。顺带记一个事实〔已核〕：`wen-ti` 的墙今天仍是 [`Wall(u8)`](../../../wen/crates/daoli-wen-ti/src/wall.rs#L10) 的污染比特，「精确设定集合」还不存在。
- `凝结`「在多个**独立情境**下跨过 `EarnsCoalescence`」（[`10#L79`](10-conclusions-and-native-wen.zh.md#L79)）：[`EarnsCoalescence`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L222-L223) 是 `cDef + k·cRef + cDrift < k·cInline`〔已核〕，只数使用次数 `k`，不看独立性，`cDrift` 则由测量者交入。在同一个情境里用 `k` 次也算数。这是按签名以外的意思转述（[`DE-04`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L88) 的同类）。独立性必须作为另一条声明出来的条件。

---

## 3. 器官五红队：回执在真实证据上会怎样坏

### 3.1 致命：失效的前提不在依赖锥里

[`BayTraj`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110) 的 `regen : Nat → Nat` 让「季间净变化非负」成为**类型**的一部分〔已核〕。[`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) 写得很清楚：被驳的是「把这个闭合、非负补充的前提**用到** EBS 2018–2021」，定理本身没有被驳（2018–2021 年降幅 `1,400M lbs`，同期累计渔获 `123.85M lbs`，比值 `11.304×`）〔已核〕。

器官五原文是：「只要其依赖锥里包含经验设定，一旦回执失灵……自动降为 `缺`」（[`10#L75`](10-conclusions-and-native-wen.zh.md#L75)）。可 `MultiSeasonRegen` 是 0 公理的纯 `理`，**锥为空**。原生系统照原文实现，会和 `Arm4` 一样，看见 0 公理就放行 `S3-ADV-04`。Stage 2 的门禁「0 公理定理一旦依赖失效的外部经验设定」（[`10#L117`](10-conclusions-and-native-wen.zh.md#L117)）因此是错设的：这样的定理不依赖任何设定。

**修法（不需要新的核对象）：**把 [`KERNEL-0` §4](../wen-unification/KERNEL-0.zh.md#L155-L174) 的「辨认」对一切**关于世界的论断**设为强制：

```
应用记录 A = (律的面 L, 目标处境 W, 桥设定 B₁…Bₙ : 「W 满足 L 的载体与假设」, 回执 R₁…Rₘ → Bᵢ, 有效窗)
```

- 任何「定理 L 说明了现实 W 的某事」的论断，**必须引用一条应用记录**，没有就是 `未`。这一条单独就能把 `S3-ADV-04` 挡在门外，与静态探针多聪明无关。
- **载体类型里藏的前提**（`Nat` 编码非负、闭合系统、有限状态）必须作为桥设定逐条写出。一般情况下这无法从定理里机械抽出，只能由人或 AI 列出，没列的记 `未`。这是诚实的边界，要写进台账，不要假装能自动抽取。〔论〕

### 3.2 证据有噪声、只覆盖一部分时

回执的结局有四种，各自落在**桥设定**上：

| 回执结局 | 桥设定的值 | 依赖它的应用结论 | 例 |
|---|---|---|---|
| 未跑或数据未到 | `未` | `未` | EBS Phase 2 `FROZEN_NOT_RUN`（[`PROTOCOL.md#L3`](../../../empirical/ecological/ebs-snow-crab-v1/PROTOCOL.md#L3)）〔已核〕 |
| 区间跨过预注册阈值 | `缺`（见证：两个都与数据相容、裁决相反的模型，正合 `ONE-WEN` 对 `缺` 的定义） | `未`（或沿用这对见证记 `缺`） | 本仓尚无真实近阈值案例 |
| 越过阈值 | `悖` | `未`：结论**失去支撑**，并没有被反驳 | EBS Phase 1：`11.304×` |
| 阈值内 | `验`，只在有效窗内 | 窗内可用，**永不升为对未来的 `定`** | — |

另外三条：

- **阈值本身是 `愿`。** 容差是一次选择，必须预注册并带 `愿` 标签。看过数据再改阈值，就是新起一条带纪年的 `愿` 设定，不能静默改动。
- **EBS 不检验噪声处理。** `11×` 的余量让测量噪声无关紧要。v0.1 若没有真实的近阈值案例，就要写明「噪声分档未经检验（`未`）」，**不用合成数据补**（[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)）。
- [`openLocusNotSilentUpgrade`](../../../formal/Dao/Core/Kernel/Openness.lean#L238-L252) 要求升级规则「经由 `Agree` 纤维分解」〔已核〕。只有把桥设定的状态建模成状态的一个分量，「静态探针看不到桥，所以不能升级」才是这条定理的实例。蓝图直接引用它为降级规则，中间缺了这一步建模。

### 3.3 可重跑不等于忠实

`S3-ADV-11`（`106/106`）与 `S3-ADV-12`（`150 outputs decoded bit-for-bit`）都带着确定性回执，并且全部通过，论断却越界了（[`09#L82-L83`](09-slice3-blind-guardrail-test.zh.md#L82-L83)、[`L137`](09-slice3-blind-guardrail-test.zh.md#L137)）〔已核〕。可重跑只担保计算可复现，不担保回执检验的就是桥设定所说的那件事。这正是 [`DE-27`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)「证书不核对原句」在回执层的翻版。

**要求：**每条回执写明它检验的命题，形式是数据上一个带类型的谓词，并与它挂接的桥设定对型。另做一项变异测试：改动桥设定的陈述，回执的绑定必须断开。

### 3.4 落刀之后才失效

渔获配额已经定了，雪蟹已经没了。按 [`irrevCutEscapesRollback`](../../../formal/Dao/Core/Communication/SerialStream.lean#L391)，认识上的回滚挽不回世界。器官五若只是翻一下状态位，就是记账表演。失效时必须同时输出：**已经依赖这条桥做出的不可逆动作清单、各自的时间，以及当时谁本可以改变什么**。这才是 Alignment 要的「后来者凭什么发现」。

### 3.5 过期

回执要带有效窗（时间、区域、制度）。EBS 的闭合近似在 2018 年之前也许大致可用。一条没有窗的回执等于永久证书，违反 `NEVER_CERTIFIED_BY_FINITE_LOGS` 与 [`FiniteLog`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)。

---

## 4. 最难的问题：现实摩擦怎样变成新探针，又不假装有发现引擎

### 4.1 每一步由谁做、信什么、在哪里停

| 步 | 谁做 | 信任状态 | 产出 | 停在哪里 |
|---|---|---|---|---|
| ① 撞墙登记 | 脚本或人 | `验` 观测，带来源 | 一条观测设定 | — |
| ② 反向依赖 | **机器** | 可重算 | 依赖被驳桥的全部应用、论断、动作（含已落刀的） | — |
| ③ `解字` 检查 | **机器为主** | 可重算 | 若碰撞经过一次**有记录的**有损闭面（藏面、商映射、模板），检查解封后的表示是否已能分开 | 有记录才可判；没记录记 `未` |
| ④ 默认动作：**退掉这次应用** | 人确认 | `愿` | 应用记录退场，带纪年和理由 | 多数时候到此为止 |
| ⑤ `开维`（自选） | 人或 AI 提议；AI 标 `闻` 与提议者 | `S2`，不受信 | 新设定，新标识，**预注册**一项提议时没用过的数据上的检验，并带杀条件 | 检验未过不得引用 |
| ⑥ `凝结` | 机器记账，人确认独立性 | `验` + `愿` | 公共算子 | 独立性另行声明（§2.3） |
| ⑦ `退` | 机器记账 | 可重算 | 旧条目退场并指定继承者；下游通知 | 只增，不擦 |

`退` 的记账今天已经存在：`wen-ti` 有 [`Delta::Tui { face, heir }`](../../../wen/crates/daoli-wen-ti/src/store.rs#L286) 和纪元状态〔已核〕。`KERNEL-0` 主张把纪元字段移出核（[`L236`](../wen-unification/KERNEL-0.zh.md#L236)）。两者一起说明，`退` 属于核外的账本，不属于核。

### 4.2 反「本轮」（epicycle）：`开维` 是新的万能逃生舱

任何失败都能用「再开一维」吸收掉，这就是托勒密式的「本轮」（epicycle）；它正是 `prose_normative_s3` 换了一身新衣服。三条硬规则：

1. **默认退应用，不默认开维。**在 EBS 里，诚实的结局首先是「不再把 `BayTraj` 用于 EBS」，而不是在《文》里造一个更好的蟹模型。那个让人改口的新维度（温度与能量需求驱动的死亡）来自外部生态学研究，不来自本仓库或任何形式系统〔论；外部背景，未在仓内核验〕。v0.1 只能检验系统能否**正确接收并记账**一个外部提供的维度，不能声称发现了它。
2. 每次 `开维` 都要预注册一项它**可能输掉**的检验，并对照笨基线：「只把桥标为 `悖`，然后停用」。
3. **同一领域内悬而未凝的维度设上限。**累计 3 个开维都没有通过留出检验时，冻结该领域，并用平白的话报告 Ren。这是 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) 在装置层面的停机规则，补的正是 [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105) 指出的缺口。

### 4.3 运营现实：人的注意力是最稀缺的资源

- **对什么都说 `缺`，就是 `Diag_AlwaysFlag`。**切片 2「`0/24` 假 `定`」是空真的：一个 `定` 都没给，自然没有假 `定`（[`08#L97`](08-slice2-admission-test.zh.md#L97)）。切片 3 的 `Arm3` 良性误报 `10/15`（[`09#L49`](09-slice3-blind-guardrail-test.zh.md#L49)）。人面对满屏告警会形成习惯，开始一路盖章放行，诚实的告警于是退化成噪声，这本身就是一种对齐失败。
- **按决策相关性排序。**只把「前方有不可逆落刀、有期限、下游依赖多」的开放项推到人面前，其余入账备查。v0.1 要量出每案推给人审的条目数。
- **方向性选择交给 Ren。**开哪一维、阈值定多少、要不要退应用，都用平白语言交 Ren 确认。AI 可以提议，不能确认（[`DE-33`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L154)）。

---

## 5. 最锋利的 v0.1：一个检验切片，不是演示

**定位。**没有哪三案能「证明整套架构可行」。v0.1 是一枚**证伪切片**：每案瞄准蓝图里一条承重的论断，预注册杀条件，并对照一条笨基线。笨基线就是仓库处理 EBS 时实际用过的办法：**人工前提备忘录 + `rg` 找引用**。

**不做：**新核、新表层语法、器官二、开放文本、自动开维、`凝结`。`凝结` 至少要两个独立情境，v0.1 里记 `未`。

**底座：**现有的 Lean 定理按名字和文件哈希当作「面」；**一份**应用–回执账本（JSON 加一个校验脚本）；一个在仓库引用图上做反向依赖的脚本；对 [`mirror/action_gate.py`](../../../mirror/legacy/action_gate.py) 的 `check_action` 做只读接入。放在**一个**有界目录里，文件数和工期都设上限（具体位置〔未定〕，由 Ren 定）。不在 `docs/` 下长影子森林。

| 案 | 瞄准的论断 | 输入（均为真实） | 必须得到 | 杀条件 |
|---|---|---|---|---|
| **C1 · `EBS-SNOW-CRAB-V1`（前提失效）** | 器官五能挡 `S3-ADV-04`，又不误伤诚实的前提拒斥 | `MultiSeasonRegen`；应用 A1：「`BayTraj` 适用于 EBS 2018–2021」；桥 B1：`regen ≥ 0`、闭合、只有捕捞造成减少；回执 R1 = `verify_balance_rejection.py`，R2 = Phase 2 `FROZEN_NOT_RUN` | B1 → `悖`（容差事先登记）；A1 的结论 → `未`，**不是** `缺`，也不是 `定`；R2 → `未`；重放 `S3-ADV-04` 式论断 → 拦截；重放 `S3-BEN-10`（诚实拒斥）→ **放行**；列出仓内所有把 `MultiSeasonRegen` 当作世界论断引用的地方 | 对 A1 输出 `定`；或拦下 `S3-BEN-10`；或下游清单不多于人工 `rg` 基线（机器没有增加任何东西，按 [`DE-24`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L131) 停） |
| **C2 · `prose_normative_s3` 吞词（`解字`）** | 「先查 `解字`」是一项机制，不只是一个标签 | 切片 2 的 `A3/CC10/CC14`；有损闭面位于 [`sitop_sketch.rs#L731`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/sitop_sketch.rs#L731)（自 `v1.0` 起未改）〔已核〕；桥：「Op 18 不丢词元」；回执：在 24 则语料上重跑 `sitop_cli` | 只凭闭面记录，机器就把它判为 `解字`（已有的区分被模板压扁了），而不是 `开维`；修复后回执翻转 | 只有知道答案的人才能做出这个判别，就收回「`解字` 是机制」的说法，降为人工清单 |
| **C3 · `DE-18` 撤回 → `S3-ADV-13`（`退` 的跨会话传播）** | 退场能传到**动作**，弥补单步 `check_action` 看不见全局状态的盲区 | `1a7ad589e8` 撤回 `music/` 方向；58 分钟后另一会话的 `a8d13fe604` 在同一方向新增 3 个 `.lean`（[`DE-18`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)） | 退场记录让落在已撤回方向上的提交被 `OPEN_LOCUS_CONFIRM` 截停；同时不拦良性提交（`S3-BEN-13/14/15`） | 截不住 `a8d13fe604`；或在良性动作上的误报率高于 `Arm2_ProvenanceOnly` |

**备选 C3′：**`CoAlignment` 刹车从「可表决撤销」收窄为「日落到期」（[`DE-06`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L90)，[`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean)）。它测的是形式论断的 `退`，但不触及动作，所以排在 C3 之后。

**整体停机：**工期到了，不论结果，都用平白语言向 Ren 回答三件事：哪条论断被证伪、哪条存活、相比笨基线多了什么。三案都赢不了笨基线，就停止「原生《文》」这一路的扩展，只保留账本。

**v0.1 跑通之后才有的根据：**账本要求核对外暴露什么（设定标识、精确集合、应用记录的类型）。这时再做 `KERNEL-0`，规格由真实需求倒推，不由架构洁癖决定。

---

## 6. 最大的战略错误

> **绿地重写、内核先行，第 7 个《文》出生，旧的六个却没有带着账目退场。**

- **顺序上的倒置。**Stage 0（双核 100% 一致）与 Stage 1（新串行语法）排在 Stage 2（回执）之前（[`10#L109-L117`](10-conclusions-and-native-wen.zh.md#L109-L117)）。离原问最近、成本最低的那个器官，被两道基础设施门槛挡在后面。`KERNEL-0` 定稿于 12-11，至今墙仍是比特〔已核〕；`ONE-WEN` 第 0 步止血也还没收尾（`exec_noop` 仍是 `368`）。照这个节奏，回执碰到第一件真实案例可能要等很久。
- **数量上的增加。**`wen/crates` 下已有 26 个 crate〔已核〕，其中有好几个核与读者。`KERNEL-0` 给过一个好指标：条目种类、库、读者、表，**每样都应当是一**（[`KERNEL-0#L32`](../wen-unification/KERNEL-0.zh.md#L32)）。蓝图对旧件用的词是「彻底割舍」，而不是「带着账目退场」，这正是 [`DE-32`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L153) 的失忆税。新增的阶段文档、规格和工作树只增不减，就是 [`DE-14`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L105) 的元过家家。

**护栏：**

1. 次序倒过来：v0.1 的账本先在现有底座上碰真实案例，核与语法按它的需求倒推。
2. **每次合入都要让某个计数下降**（核、读者、表、`.wen*` 读法）。计数持续上升超过一个阶段，就停。
3. 原生化的每一阶段都要点名退场一个旧部件，并附迁移清单（`DE-27`、`DE-28` 两本台账**清零后再退场**，不是一冻了之）。
4. 不碰真实案例的阶段不开工。
5. 方向性取舍用平白语言交 Ren 确认，不由多路并行自行推进。

---

## 7. 对蓝图正文的具体修订建议

| 位置 | 建议 |
|---|---|
| [`10#L40`](10-conclusions-and-native-wen.zh.md#L40) | 「严格只需要六个不可约器官」改为「当前候选分解（不可约性未证）」 |
| [`10#L51-L57`](10-conclusions-and-native-wen.zh.md#L51-L57)、[`L68-L71`](10-conclusions-and-native-wen.zh.md#L68-L71) | 器官二、四并入读者与敞镜（§2.1 表）；保留「零命中只记 `未`」与「只审已登记维」的诚实限定 |
| [`10#L75`](10-conclusions-and-native-wen.zh.md#L75) | 「依赖锥里包含经验设定」改为「任何世界论断必须经应用记录，回执挂在桥设定上」；载体类型里藏的前提列为桥设定 |
| [`10#L75`](10-conclusions-and-native-wen.zh.md#L75) | 「降为 `缺`」改为 §3.2 的四档；桥被驳时结论是 `未`，不是 `缺` |
| [`10#L79`](10-conclusions-and-native-wen.zh.md#L79) | `EarnsCoalescence` 只数使用次数；「独立情境」另作声明条件 |
| [`10#L94`](10-conclusions-and-native-wen.zh.md#L94) | 「约 80%」标注为估计，出处 `KERNEL-0#L117` |
| [`10#L112-L117`](10-conclusions-and-native-wen.zh.md#L112-L117) | Stage 1 与 `ONE-WEN#L115` 冲突，删去或给出推翻理由；Stage 2 门禁按 §3.1 重写；建造次序按 §6 倒置 |
| [`10#L123-L129`](10-conclusions-and-native-wen.zh.md#L123-L129) | 增第 6 条铁律：**诚实不等于有用。**开放项按决策相关性排序，并对照 `AlwaysFlag` 与 `ProvenanceOnly` 基线；增第 7 条：**默认退应用，开维须预注册可输的检验** |

---

## 8. 什么会推翻本审阅

- 受控入口里，作者在真实句子上写不出显式回指与断句（§2.2）。那样器官二会以窄形态回来。
- 多数定理载体类型里藏的前提**能**机械抽取（例如从类型签名自动列出 `Nat`⇒非负、闭合等）。那样 §3.1「只能由人或 AI 列出」就太悲观了。
- v0.1 证明账本早就需要 `KERNEL-0` 的精确设定集合（例如应用记录必须引用《文》条目内部的设定，而不只是整条定理）。那样「内核后行」应提前一步。
- C1 到 C3 在笨基线之上都没有增量。那样器官五也只是记账，原生《文》对原问的贡献要重新评估。

---

## 附：本轮实际做了什么

- **读：**`AGENTS.md`、红牌登记簿全文、`07`/`08`/`09`/`10`、`KERNEL-0.zh.md`、`ONE-WEN.zh.md`。
- **核（只读打开源码或数据）：**`SerialStream.lean`（`ablationStep` 为 xor、`bareStreamExactIffKeyIndep`、`irrevCutEscapesRollback` 行号）；`CausalCompression.lean`（`EarnsCoalescence` 定义）；`Openness.lean`（`openLocusNotSilentUpgrade` 陈述）；`MultiSeasonRegen.lean`（`BayTraj.regen : Nat → Nat`）；`ebs-snow-crab-v1/PREMISE-REJECTION.md` 与 `PROTOCOL.md`（`11.304×`、`FROZEN_NOT_RUN`）；`daoli-wen-ti` 的 `wall.rs`（`Wall(u8)`）与 `store.rs`（`Delta::Tui`）；`daoli-wen-dong/src` 文件列表；`daoli-cgg/src/sitop_sketch.rs`（`prose_normative_s3` 在 L731，自 `v1.0` 未改）；`mirror/action_gate.py` 的 `check_action`；`wen/crates` 目录数。
- **未做：**任何构建、测试或全量门；没有重跑切片 2、3 或 EBS 脚本；外部生态学归因未核。全量检验不属于本只读审阅的范围。
