# 「文」的本质初探：串行拓扑变换与信息流动力学

> **日期：** 2026-12-17  
> **状态：** `[探索笔记 / 概念分析 / 开放问题]`  
> **探究定位：** 本文的主线是追问 **「文」的本性（the nature of 「文」）**——尝试完整理解这个串行符号动力学系统如何运作、如何聚焦、如何生成结构并与现实双向演化。其中派生出的「文之 Alignment」问题仅作独立存记，暂不将整个探究收归 Alignment。  
> **红线自检（[`DE-23`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）：** 本文不主张古汉语或文言形态具有超越其他语言的逻辑或信息论特权。恰恰相反，任何语言在实时理解中都在驱动语境状态演化；文言文之所以格外有启发性，是因为它剥除了形态屈折与显式西方括号，把**「一维串行流如何驱动高维境拓扑变化」**这一底层机制裸露得最直接。

---

> **回看原例。** 下文保留最初的猜想。简帛可以有分隔标记，字面也未必记录音变。虚词的作用须连同构式辨认，参见[汉字与文言的组合地图](../../notes/CHINESE-COMPOSITION.zh.md)。哪种合并影响后续判断，见[两个「莫」和两次问答的重放](../../notes/WEN-COMPOSITION.zh.md)。这些例子也允许句法树加指代索引的解释。

## 一、为什么文言文裸露了「文」的拓扑本性

用传统的「刚性语法树 / 积木拼装」视角（先锁死词性，再用显式括号和从句搭出静态句法树）去读文言文，会觉得处处是「省略」和「活用」；但若反过来从**境空间上的拓扑形变**来看，这些现象恰恰是最自然的常规操作：

1. **词类活用 = 角色由局部邻域与嵌入方向诱导**  
   如「道可道」「老吾老」「明明德」，同一个字并非先贴死静态词性标签再强行转换，而更像一个局部载体/开集——它被嵌入到流形中的哪一个位置、与邻域如何连接，当场诱导出它此刻的作用方向（指称、施动、使动或意动）。
2. **无标点流水句与零回指 = 在字流上铺「覆盖」并做「粘合」**  
   古典文本原本没有标点，主语也常在句间隐去并顺流漂移。阅读过程不是解析一棵预定的树，而是在连续字流上**划定局部开集覆盖（断句）**，再将相邻片段的指代与语境**粘合**起来。换一种断句，就是换了一套覆盖与粘合方式，整体拓扑随之改变。
3. **虚词不是实体对象，而是「拓扑手术算子」**  
   实词提供局部区域与内容，而「之、者、而、以、于、则、乃」等虚词本身几乎不承载孤立实体，专门负责改变连接方式：
   - **`之`**：把一段展开的关系折叠、压扁成可被再次挂载的整体（类似子空间的收口与商压）；
   - **`者`**：按某种性质切出一个子空间；
   - **`而`**：让路径延续或折返（改变局部方向与曲率）；
   - **`则 / 乃`**：跨越临界边界，跃迁进下一个邻域。
4. **竹简换行 / 另起一行 / 缩进（indent）= 局部坐标卡与作用域收口**  
   纯平铺的一维流很快会互相缠绕。竹简上的换行、另起一简、抬头、留白与缩进，在拓扑上相当于**压栈切入一张局部坐标卡（chart）**：把内部细节算完，再将其收口成公开边界（「面」）粘回主干流。没有这种层级收口，串行流承载不了跨尺度的复杂结构。
5. **比兴与类比说理 = 跨领域的保不变量形变**  
   《孟子》《庄子》式的推演常不是 `A ⇒ B ⇒ C` 的离散符号链，而是把同一套关系结构从「水」拉扯到「器」、从「鱼」拉扯到「政」——具体对象悉数替换，但**连通性、边界、守恒或亏空等拓扑不变量没有被撕裂**。

---

## 二、核心动力学：1D 串行算子流驱动高维「境」空间

这里有一个根本张力：**现实与「境」是高维、并发、纠缠的；而「文」是一维、串行、离散的（字流 / 竹简流 / token 流）。**

一条一维串行流之所以能驱动高维变化，是因为**「文」本身不是那个高维空间，而是一串作用于境空间上的算子流（operator stream）**：

> `境₀ —(字/句₁)→ 境₁ —(字/句₂)→ 境₂ —…→ 境ₜ`

### 2.1 不只是平滑同胚：三类决定性的非同胚拓扑事件

若只是纯同胚（连续双射变形），既不会压缩信息，也不会暴露冲突。在串行算子流的演化里，真正关键的变化往往是非同胚的：

1. **商压缩（Quotient）与纤维分裂**  
   文言高度凝练，本质上是把高维语境通过**商映射**压进短短几个字。压缩后表面字流依然平滑连续，底下却可能掩盖了**两条走向相反的真实处境**——即形式内核里的纤维分裂（`FiberSplit`，对照 [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)）。从拓扑视角看，问题不只是「有歧义」，而是：**哪一维被商压缩抹平了？补回哪一条「境」，分裂才会解开？**
2. **局部处处顺滑，全局却粘不上（有「洞」/ 曲率）**  
   每相邻两句的过渡都可以极其自然（局部截面存在），但绕行一圈试图拼回整体时，前提已在不知不觉中移位——**局部可通，全局截面粘不起来**（对应 `CoverSite` 粘合失败）。许多格言「句句顺理成章、落地却偷换概念」，几何根源正在于此。
3. **虚词与断句处的临界相变**  
   若把文本看作读者「当前境（尚被容许的解释与可能空间）」随字流演化的轨迹，大多数实词负责让该区域收缩、平移或微调；而「然、非、唯、则」或一个关键断句点，则类似 **Morse 理论中的临界点**——跨过这一步，连通分支会突然切开或合并。

### 2.2 同一条串行流中的五种动作区分

在这套动力学里，「文」看似一直在往后吐字，其实在做五件性质不同的事：

| 动作 | 在动力学中的本质 | 与相邻动作的界线 |
|---|---|---|
| **聚焦** | 不断排除不相容区域、细化局部邻域，使可行域收缩到当下关切的关键边界上 | 聚焦只让范围变窄，本身不保证前提没偷换 |
| **讲道理** | 沿串行变形路径检验：从 `境₀` 到 `境ₜ`，**承诺过的不变量是否全程守住**，未跨断层偷换口径 | 煽动与叙事也聚焦，但可容忍局部顺滑、暗渡陈仓；讲道理拒绝偷偷撕裂不变量 |
| **做决策** | 从可回退的符号/认知形变，跨入**不可逆的现实切分** | 文本推演可以翻回上一简重写；决策一旦落入现实，便永久关闭了一部分未来可能空间 |
| **换行 / 断简 / 缩进** | 局部坐标卡压栈与边界收口 | 把内部演化打包成简洁界面，避免一维流在多尺度结构下爆栈或混淆作用域 |
| **自身之「道」** | **须严格区分两层：**① **行文/动力学之「道」**（整条流背后贯穿始终的生成法则与不变量，「一以贯之」）；② **价值取向之「道」**（究竟该往哪走） | 截然相反的目标都能各自构造出极聚焦、极自洽的动力学之「道」；**价值取向不能由串行拓扑自己包办**，这里触及律义之界 `独 ⊭`（对照 [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)） |

---

## 三、完整系统图景的四个直觉与硬边界

审视「文」作为一个完整系统如何与世界咬合时，以下四条直觉分别踩在了不同的实地上：

### 3.1 产生共识（Coordination）：为什么沟通必须串行化

大脑内部（以及神经网络隐层内部）都是高度并行的连续高维系统，但主体之间几乎普遍收束到 **1D 串行符号流** 来达成协作。原因在于：**两个异构系统无法直接拷贝彼此的高维内部状态。**

1D 串行流是一种极低带宽、强鲁棒性的**同步协议**：即便甲乙双方的起点 `境₀` 差异极大，只要双方按**同一次序**共同走过 `w₁, w₂, …, wₜ` 这一串算子，只要算子串约束得够紧，走完之后双方在当前关心的**公共投影面**上就会被拉进同一个对齐子空间——这就是共识与协作的生成机制。

**结构性脆弱处：** 这种共识只发生在「这串文投影并约束到的公共面」上；未被触及的隐藏维度在双方内部依然各异。一旦环境变化将隐藏维度掀出水面，表面坚固的共识会骤然撕裂。

### 3.2 不断扩展现实（Expanding Reality）

符号流不会凭空制造物质，但它能从原本混沌黏连的经验里切出一道新边界，并将其稳定为一个可复用的新算子（例如「零」「契约」「边界条件」「不变量」）。一旦新算子进入公共符号流，主体们就能以它为台阶，组合并抵达**物理上早就允许、但此前因无法稳定指认与协作而从未成真的新现实**。

### 3.3 「表达一切」的边界修正：开放逼近，而非全知装袋

- **成立的一面（开放可扩展）：** 「文」没有预先封死的题材天花板；遇未见之物，可以通过组合或引新算子持续开辟新维度。
- **不成立的一面（静态装下一切）：** 任何有限、可判定的串行符号系统都无法一次性无遗漏地装下全部现实：
  1. **投影必有漏（模世之界 `验 ⊭`）：** 有限长 1D 串行流必然是高维现实的商投影，总存在「文上完全相同、现实走向相反」的分裂；
  2. **同层不可自封：** 一致的形式系统无法在同层内完整表达并担保自身的全部边界；
  3. **具身实时闭环：** 某些高维连续耦合反馈（如精细的实时身体协调），强行串行化会丢失闭环相位。

因此，「文」真正强悍之处**不在于无所不包，而在于撞到自身表达边界时，能把「缺口」诚实地显影出来**，指明哪里需要切分新维或回到现场。

### 3.4 「演化回来」（Reflexive Co-Evolution）：活闭环与死循环的分水岭

「文」在运作之后确实会反过来重塑「文」自身，但这里必须守住**外部现实**那一环：

- **活的回流（开放演化）：**  
  `文 → 聚焦 / 讲理 / 协作 → 决策切入现实 → 现实给出意外、失败与阻力 → 旧覆盖粘合破裂 → 倒逼词表、算子与语法拓扑改写`  
  在这里，「文」不只是旁观现实的镜子，而本身就是现实演化闭环里的一个活器官。
- **死的回流（闭环过家家）：**  
  `文 → 文 → 文`——绕过现实阻力与不可逆后果，仅在符号系统内部自我诠释、自我叠床架屋。它表面上也会显得越来越精致、越来越「自洽」，却已与真实处境脱钩。

---

## 四、自然派生的「文之 Alignment」问题（独立存记）

> **说明：** 以下问题是上述「文之本性」在人机共处时的直接推论；此处单独记下作为后续接榫点，不在此刻取代对「文」本身完整图景的追问。

若共识的本质是「两个异构主体沿同一串 1D 算子流在公共投影面上收缩对齐」，那么一个极具体的对齐问题便浮出水面：

> **当两个主体（如人与 AI）沿着同一条 1D 串行文流「越来越聚焦」、并即将跨过不可逆决策的门槛时——双方在表面字流和公共投影面上完全对齐，却如何在落刀之前，察觉彼此底下的高维「境」拓扑其实已经悄悄分岔、隐藏维度上正走向相反的未来？**

---

## 五、继续追问「文」之本质的开放问题

沿着当前的探究方向，接下来最值得直接追问的三个问题是：

1. **最小数学结构与现有框架的对照（已收口）：**  
   见 [`01`](../../../history/design-archive/nature-of-wen/01-minimal-math-model.zh.md)、[`10`](10-conclusions-and-native-wen.zh.md)、[`26`](26-blueprint-v5-final.zh.md) 与 [`35`](../../../history/design-archive/nature-of-wen/35-option-b-convergence.zh.md)，已完成原生六器官划分与 `Option B` 收敛。
2. **「演化回来」的无神谕微观机制（已在 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) + [`37`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) 闭合）：**  
   证毕动作词探针等价于 `Continuation.Same` 上限、驱动内生开维、`EarnsCoalescence` 拒绝零杠杆别名及 depth-4 宏升维，并于 [`exp_theory`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md) E1 验证（`M_Genesis` `3/3` 分离、`prod_traps = 0`、`EnvC/D` 诚实退回）。
3. **高维多主体 1D 聚焦条件与接地壁垒（已在 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean) + [`37`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) 闭合）：**  
   证毕串行容量下界 $B^T < |R|$ 鸽笼劈裂、$d$ 维 `CoordFocusAgent` 全轴聚焦 vs 缺轴正交残裂，及纯 `文 → 文` 置换对称墙破壁定理，并于 E2 验证（`R5` `180/180` vs `R1` `0/180`、`R2` `83/180`、`R3` `54/180`、`R4` `5/180`）。

> **现状总判：** 主线理论骨架（`01..06` + `Dao.Core.OperatorGenesis` + `Dao.Core.NondetSerialSync` + `exp_theory` + [`37`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) + [`41`](../../../history/design-archive/nature-of-wen/41-nondet-noisy-bounded-sync.zh.md)）已闭合 §五 所列三大核心命题，并将 1D 串行同步从确定性 `foldl` 正式升至非确定信念收缩、带噪容差、时限余量守卫与决前探针暴露消歧充要条件，具备完整理论地基。

---

## 六、本卷专题档案与红队综合索引

| 文档 | 定位 | 核心产出与审计状态 |
|---|---|---|
| [`01-minimal-math-model.zh.md`](../../../history/design-archive/nature-of-wen/01-minimal-math-model.zh.md) | 最小数学结构与内核对照 | 对比 SFCTS / 范畴 / 余代数，给出 3 玩具反例与 `Dao.Core` 5 处缺口（已按 `07` 降级裸字流与 10 元组自封） |
| [`02-scope-and-multiscale.zh.md`](02-scope-and-multiscale.zh.md) | 多尺度作用域与非树粘合 | 用流水句、互文、兼语与无标点断句击穿刚性树；确立 `CoverSite` + `LinSection` + `FramedWeb` P1–P3 闭面边界 |
| [`03-contractive-synchronization.zh.md`](../../../history/design-archive/nature-of-wen/03-contractive-synchronization.zh.md) | 收缩同步与决策前探针 | 给出 S1–S4 同步条件、假共识不对称定理与 P1–P5 决前探针（已按 `07` 剥除 $\prod\lambda_k$ 并限缩 P1 为已知维审计） |
| [`04-classical-text-anatomy.zh.md`](04-classical-text-anatomy.zh.md) | 古汉语 8 则实证盲检台 | `A1`–`A4` 正检 + `B1`–`B4` 硬对抗（`CGG4 F5` `62.5%` 撞键、缺席对比 `Alt`）+ `DE-23` 四栏对照（`A3` 已纠正为顺序因果链） |
| [`05-reflexive-evolution.zh.md`](../../../history/design-archive/nature-of-wen/05-reflexive-evolution.zh.md) | 演化回来与现实扩展 | 区分特设补丁 / `文→文` 死循环 / `解字→开维→凝结→退`，锚定雪蟹 `11.304×` 拒斥（已标明探针发现与门禁缺口） |
| [`06-neural-and-wen-bridge.zh.md`](../../../history/design-archive/nature-of-wen/06-neural-and-wen-bridge.zh.md) | 神经流形与《文》桥接 | 对账 `wen4` 账本（`172/256`、`368/4,038`）、`MIR-RRI-2 v3` 败绩，界定现役方案 C（`mirror/×wen/`）与门控方案 D |
| [`07-adversarial-critique.zh.md`](../../../history/design-archive/nature-of-wen/07-adversarial-critique.zh.md) | 独立红队对抗审计 | 剥除修辞通胀、核查 `DE-23`–`DE-31` 与 244 条链接、揭露 5 组跨轨矛盾并定下废弃/降级清单 |
| [`08-slice2-admission-test.zh.md`](08-slice2-admission-test.zh.md) | 切片 2 零模板准入实测 | 24 则原典（`A1`–`A4`/`B1`–`B4` + `CGG4 F5` `CC01`–`CC16`）实测均 **`0/24` `定`**、触发 **`STOP` 停机线**（停止开放自然古汉语方案 D 推广） |
| [`09-slice3-blind-guardrail-test.zh.md`](../../../history/design-archive/nature-of-wen/09-slice3-blind-guardrail-test.zh.md) | 切片 3 双向盲锁护栏检验 | 100% 不重合盲测集 `SLICE3-BLIND-V1`（`n = 30`）上 `Arm4_StructuralProbe` 得 `11/4/4/11`（Recall `0.7333` `G1 PASS`、BenFPR `0.2667` `G2 FAIL`、vs `Arm2` `p = 0.179565` `G3 FAIL`），触发 **`DEFEATED / STOP`** 并揭示 `STRUCTURAL_AXIOM_WITNESS` 前提外推漏报洞（`S3-ADV-04`） |
| [`SYNTHESIS.zh.md`](../../../history/design-archive/nature-of-wen/SYNTHESIS.zh.md) | **红队审定总综合** | 收束存活架构（上下文键控离散覆盖转移 + 方案 C 基线）、竞争对比、五维认识论台账、派生对齐子问与 3 个极小下一步（切片 1 含 `ScopedCharts` 已证、切片 2/3 均已触发 `STOP`） |
| [`10-conclusions-and-native-wen.zh.md`](10-conclusions-and-native-wen.zh.md) | **总定论与原生完整版《文》蓝图** | 收拢三波三片定论，不妥协于旧债，给出原生完整版《文》的六大不可约器官、现有代码复用/割舍清账、四阶段建造序与五条反过家家铁律 |
| [`review-neon.zh.md`](../../../history/design-archive/nature-of-wen/review-neon.zh.md) | **独立审阅：Gemini 4 Neon (High)** | 指出器官一/二缺乏降落契约、`Alt` 逐词不可写与回执混淆 `缺/未` 漏洞；给出 `.wen1` + `WIR-1` 规格、`KERNEL-0` 无翻译降落及 S0/S1 验收与停机线 |
| [`review-carbon.zh.md`](../../../history/design-archive/nature-of-wen/review-carbon.zh.md) | **独立审阅：Gemini 4 Carbon (High)** | 代码级核查发现 `wen-ti`+`wen-li` 净肌肉实为 `~52%`（6 处隐患）、`daoli-wen-core` 绑死 `kernel-v2` 不可复用、漏算 `skin`/`dong` 与 5 把仓内硬锁；提出 5 包 Strangler-Fig 蓝图与 3 批退场触发器 |
| [`review-opus.zh.md`](../../../history/design-archive/nature-of-wen/review-opus.zh.md) | **独立审阅：Claude Opus 5.5 (High)** | 第一性原理砍薄为 `3+1`、揭露 `BayTraj` 载体假设不在依赖锥的致命漏洞并设计 `ApplicationRecord` 与 4 档非二值回执、反「本轮」开维约束及 `v0.1` 先行战略 |
| [`review-astra.zh.md`](../../../history/design-archive/nature-of-wen/review-astra.zh.md) | **独立审阅：Codex Astra (High)** | 实证 P0-1（多根同面 vs 精确墙冲突→三分 `FaceId/RootId/UseId`）、P0-2（自产目标闭环 `DE-27`）、P0-4（雪蟹驳斥回执误认证无关表漏洞），界定 `SerialStream` 窄化边界与硬停机规则 |
| [`NATIVE-WEN-BLUEPRINT.zh.md`](../../../history/design-archive/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md) | **终局原生《文》工程与数学总蓝图（v1）** | 综合四模型裁决收束为四层正交架构（`3+1`），统一 `FaceId/RootId/UseId`、`.wen1`/`WIR-1`、强制 `ApplicationRecord` 与非二值回执账本、`mirror/` 冻结锁与演化闭环，附双案例端到端走查及 `v0.1 → M0–M3` 无包袱过渡方案（v2 修订见 `16`） |
| [`11-root-cause-fragmentation.zh.md`](../../../history/design-archive/nature-of-wen/11-root-cause-fragmentation.zh.md) | **Wave 5 · 根因解剖** | 诊断《文 1》→ Wave 4「非法坍缩 ↔ 过度割裂」摆锤病理；区分 6 道定理强制壁垒（A1–A6）与 6 处错误范畴切分（B1–B6）；指出 Wave 4 未愈合的 6 处断裂（W1–W6）及 5 道重构考题 |
| [`12-complete-topo-dynamics.zh.md`](12-complete-topo-dynamics.zh.md) | **Wave 5 · 完整拓扑动力学图景** | 剥除伪几何修辞，建立双层带纤维观察站点转移系统 $\mathfrak{W}$；统一 $\tau_\pi$ 与 Alexandrov 格、四元组算子、`CoverSite` vs `ScopedCharts`、三类障碍分家、不可逆 `Cut`、`Synced ↔ ResetsOn` 与 `解字/开维/凝结/退` |
| [`13-fundamental-categories.zh.md`](../../../history/design-archive/nature-of-wen/13-fundamental-categories.zh.md) | **Wave 5 · 最小正交元范畴** | 审计全仓四代切分，推导 `C1–C6` 最小正交底座与成对不可合并矩阵；消解 `Posit`/`BridgePosit`、`Cover`/`Scope` 及 `证懂说行演化` 分裂，并通过 5 大仓内锚点压力测试 |
| [`14-foundation-tension-audit.zh.md`](../../../history/design-archive/nature-of-wen/14-foundation-tension-audit.zh.md) | **Wave 5 · 基础张力审计** | 剖析静态 CIC 中心主义与 `WIR-1`/`Prelude-0`/`Posit` 双轨病因；正面对比 Foundation I / II / III，裁定采纳 Foundation III（`KERNEL-0⁻` 纯 `理` + `事/验` + `Φ`）并设 `F-III-1/2` 可证伪检验 |
| [`15-deep-review-astra.zh.md`](../../../history/design-archive/nature-of-wen/15-deep-review-astra.zh.md) | **Wave 5 · Codex Astra 独立深审** | `cx -m astra -e high --fresh` 只读深审与逐行复核：指出 `3+1` 混轴、`WIR-1`/宿主执行裂缝、案例一传感器矛盾与类型错配、案例二 `BayTraj` vs `FisheryParams` 跳步反例、`swap` `Continuation.Same` 反例，确立 Foundation III 与 `Interpretation` 五义务 |
| [`16-unified-picture-and-blueprint-v2.zh.md`](../../../history/design-archive/nature-of-wen/16-unified-picture-and-blueprint-v2.zh.md) | **Wave 5 终局综合与蓝图 v2** | 汇合 `11`–`15` 给出根病灶终诊、零伪术语完整拓扑动力学全景、极简四元语义责任表、Foundation III 终极裁决、对 `NATIVE-WEN-BLUEPRINT.zh.md` 的精确增保砍清单及 7 项有界判别前进路径（已被 [`19`](../../../history/design-archive/nature-of-wen/19-blueprint-v3.zh.md) / [`22`](../../../history/design-archive/nature-of-wen/22-blueprint-v4.zh.md) 修订） |
| [`17a-v2-cut-and-phi-audit.zh.md`](../../../history/design-archive/nature-of-wen/17a-v2-cut-and-phi-audit.zh.md) | **Cycle-A · v2 切分与 `Φ` 审计** | 拆解 `Φ` 悖论为 `Φ_ref ∘ Φ_ground`、守住 `KERNEL-0⁻` 纯 `2` 条目并将 `OpenSlot`/`WallTaint` 置入核外 `Φ`、建立 `M2 × M3` 主动探针耦合律与 1D 活交流闭环 |
| [`17b-v2-dynamics-completeness.zh.md`](../../../history/design-archive/nature-of-wen/17b-v2-dynamics-completeness.zh.md) | **Cycle-A · v2 动力学完备性审计** | 指出 v2 滞留确定性 `foldl`、补充非确定/随机/期限动力学、异步 `FENCE` 与世系污名、带 `StageEpoch` 迁移、有限生命周期 `NormRecord` 及全系统 6 条缺失反馈边 |
| [`18-v2-review-astra.zh.md`](../../../history/design-archive/nature-of-wen/18-v2-review-astra.zh.md) | **Cycle-A · Codex Astra 独立深审** | `cx -m astra -e high --fresh` 独立只读审计：撤回 Foundation III 先验终局宣称，揭露 `Φ` 空/循环证明、`lossyFaceSeal` 翻转反例 A5、`BayTraj` 字段展开两难、`BrakeReview` 死锁与自适应 `xor` 同步，建议接入 `Guarantee + Handoff + PersistentCompat` |
| [`19-blueprint-v3.zh.md`](../../../history/design-archive/nature-of-wen/19-blueprint-v3.zh.md) | **原生《文》统一蓝图 V3** | 吸收 `17a`/`17b`/`18` 升级为 `Φ=(Φ_ref, Φ_check, Φ_ground)`、`Handoff.Channel`、`SameRel`、`StageEpoch + Migrate` 与可执行 `NormRecord`，附 3 条端到端走查与 `D1–D15`（Cycle-B 审出 P0 断口，已被 [`22`](../../../history/design-archive/nature-of-wen/22-blueprint-v4.zh.md) 收敛修订） |
| [`20-v3-redteam-audit.zh.md`](../../../history/design-archive/nature-of-wen/20-v3-redteam-audit.zh.md) | **Cycle-B · V3 独立红队审计** | 严格单向隔离审计：手算击穿 V3 案例一/三（`lossyFaceSeal` 外层 `swap`、`Handoff.Covers` 跨空间错用、`WorldNode.taint` 互斥覆盖、小数时钟与逾期偷跑、`NormBrake` 角色错乱、`seq=3/6` 冲突），纠正案例二 `mirror/` `P0-4` 误述并要求止纸面进 `v0.1` |
| [`21-v3-review-astra.zh.md`](../../../history/design-archive/nature-of-wen/21-v3-review-astra.zh.md) | **Cycle-B · Codex Astra V3 独立深审** | `cx -m astra -e high --fresh` 独立审计（`01a28333-7ba4-71e2-abc9-32336de27478`）：查出 `TimedSim (Lift+Realize)` 丢掉存在性恢复 `Reach/OpenFuture`、V3 `Φ` 非空/去循环/TCB 断口、`Migrate` 同期限偷换语义、`NormBrake` 残余预算卡死日落及 `bridges_ledger.json` Schema bug，给出 4 项 `v0.1` 有界实验 |
| [`22-blueprint-v4.zh.md`](../../../history/design-archive/nature-of-wen/22-blueprint-v4.zh.md) | **收敛草案蓝图 V4（已被 V5 修订）** | 收敛状态判决、回应 `20`+`21` 初版修复、3 条端到端走查、V2→V3→V4 演化台账及 `v0.1` 四步实验草案（六轨复审见 `23a`–`25`，本系列终稿见 [`26`](26-blueprint-v5-final.zh.md)） |
| [`23a-v4-formal-math-audit.zh.md`](../../../history/design-archive/nature-of-wen/23a-v4-formal-math-audit.zh.md) | **Cycle-C · V4 形式数学与 Lean 审计** | 检出 2 P0（五类表第 1 类反向 `Guarantee.Simulation`、第 2 类 `OpenFuture` 漏绑定/缺反向覆盖）、5 P1（`lossyFaceSeal` 规则 2/3、`NonVacResetsOn`、`DE-30` 等）及 3 P2 勘误 |
| [`23b-v4-concurrency-governance-redteam.zh.md`](../../../history/design-archive/nature-of-wen/23b-v4-concurrency-governance-redteam.zh.md) | **Cycle-C · 并发拓扑与治理红队审计** | 检出 8 P0（`ReconciliationCut × ancestry` 活锁、非原子 `LocallyQueued`、Clock-Pumping DoS、`reinvokeBudget` 一次性锁死、缺 `HumanReauthorize` 等）、6 P1 与 3 P2 |
| [`23c-v4-code-and-experiment-audit.zh.md`](../../../history/design-archive/nature-of-wen/23c-v4-code-and-experiment-audit.zh.md) | **Cycle-C · 源码实态、功效与锁冲突核查** | 核实实验 A 7 项与现役失效（`test_thermometer` 1/5 FAIL、雪蟹 `FREEZE-SPEC` 4/4 失配）、给出实验 D 精确 McNemar 功效表（$N \ge 80\text{–}120$）与 22 路径脏文件图 |
| [`23d-v4-minimalist-pruning.zh.md`](../../../history/design-archive/nature-of-wen/23d-v4-minimalist-pruning.zh.md) | **Cycle-C · 奥卡姆剃刀极简裁剪** | `Δ-1..Δ-7`：物理拆分 `UseDecl` 与 `EvalUse`、删 V3/`M0` 孤儿字段、单点真源与顶层 `auditDebts`、独立 `contestations`、将 `Exp C` 从 `Exp A→B→D` 解耦 |
| [`24-v4-review-claude-opus.zh.md`](../../../history/design-archive/nature-of-wen/24-v4-review-claude-opus.zh.md) | **Cycle-C · Claude Opus 5.5 High 独立审阅** | 透明标注 `claude -p` 账单阻塞后由 Antigravity Claude Opus 5.5 High 完成：3 P0（第 1/2 类反例、实验 D 样本域/过家家与统计效力）、11 P1（移 `⑦` 出 `v0.1a`、增 `actualInD`、`AmendObligation` 等）与 `DE-14` 停笔警报 |
| [`25-v4-review-astra.zh.md`](../../../history/design-archive/nature-of-wen/25-v4-review-astra.zh.md) | **Cycle-C · Codex Astra High 独立深审** | `cx -m astra -e high --fresh` 独立审计（`01a28345-5a99-7241-93ac-ca69348ff2fa`）：裁定 HOLD 冻结仅允 `v0.1a`，检出 10 P0（含 `verify_wen4_action_footprint` 断路、`INDEPENDENT_DUAL_KERNEL` 冒领、McNemar 方向门、探前全分支）与 10 P1 |
| [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) | **终局收口蓝图 V5（最终纸面冻结版）** | **这一系列蓝图的终稿，已冻结。《文》的核心现在实现了什么，见 [`WEN-CORE-SPEC-V1`](../wen-unification/WEN-CORE-SPEC-V1.zh.md)。** 六审计分板与已知 P0/P1 收口矩阵、Core Spec vs Ref Impl 分离、`clockUnitStep` 严守版 3 走查、`v0.1a` 工作单（含 SHA-256 锁/脏文件约束）+ 实验 D 预注册功效门、最终停笔与 `STOP-1..5` 判决 |
| [`exp_c/README.zh.md`](../../../history/design-archive/nature-of-wen/exp_c/README.zh.md) | **Exp C · V5 状态机独立自检** | 解耦非阻塞脚本 [`verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py)（`295 LOC`、纯标准库、0 裸 `assert`、0 浮点、0 导入 `mirror/`/`wen/`）：`54/54 PASS`（`43` 对抗场景 `S1–S5` + `11` 步真实转移 `3A/3B` 重放；`P1-08`..`P1-10`/`P2-02` 见 [`33`](../../../history/design-archive/nature-of-wen/33-stage2-p0-reaudit-astra.zh.md) 仍为 `PARTIAL`），不作 `M0` 经验依据（`DE-09/DE-31`） |
| [`27-v01b-stop2-cost-spec.zh.md`](../../../history/design-archive/nature-of-wen/27-v01b-stop2-cost-spec.zh.md) | **`v0.1b` `STOP-2` 工程代价与靶标规范** | 冻结 `STOP-2` `3×` 确定性代价口径（`M_LOC` / `M_SPEC` / `M_AUDIT`）、`D-Ledger` vs `D-Phi` 对等规则、三靶标 `T-B1..T-B3` 与 `MultiSeasonRegen` / `Handoff.after` 证伪准出标准（注：下游百例 `Exp D` 门禁已于 2026-12-18 依 `AGENTS.md` 第三把尺子退役，`M_AUDIT` 人工计时暂缓） |
| `28-exp-d-preregistration-draft.zh.md` *(已退役)* | **`v0.1c` 实验 D 前瞻预注册草案（已退役）** | 临床发表级 `N = 80–120` 盲测门禁已于 2026-12-18 撤销（完整快照保存于 `refs/salvage/retired-exp-d-20261218`），不为自身工程/理论工作保留百例统计显著性门禁；不对 `ΔΦ` 宣称统计学显著优于 `D-Ledger` |
| [`29-worktree-cleanup-audit.zh.md`](../../../history/design-archive/nature-of-wen/29-worktree-cleanup-audit.zh.md) | **Worktree 与残留目录只读清理审计** | 盘点 14 个去重后 `theories` 关联工作树与残留缓存（`11` 项 `[SAFE-ORPHAN/EMPTY]` `1.74 GiB` + `3` 项 `[NEEDS-SALVAGE-FIRST]` `7.39 GiB`，总可回收 `9.13 GiB` / `9.80 GB`），列明零破坏逐项确认清单与已执行安全回收回执 |
| [`exp_b/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md) | **Exp B · 三靶标原型与 `STOP-2` v1→v4 实测** | 冻结 `cost_counter.py` / `d_ledger.py` 下演化至 **`v4 P0-Hardened`**：`13/13` 基线 + `9/9` 单元变异 + `13/13` 源码变异 E2E + `4/4` Astra 回归全过，诚实测得 **`R_LOC = 473/120 (~3.94x)`**、**`R_SPEC = 480/143 (~3.35x)`** 触发 **`STOP-2 S2-B`**（[`33`](../../../history/design-archive/nature-of-wen/33-stage2-p0-reaudit-astra.zh.md) 裁定 `S2-A` 撤回为 `UNVERIFIED`、`M_AUDIT` 待人工计时） |
| [`exp_b/AUDIT-V2.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/AUDIT-V2.zh.md) | **Thin `Exp B` v2 独立反作弊审计** | **裁决：`CONDITIONAL-PASS (pending human M_AUDIT)`**——核实 v2 裁判与基线 SHA-256 零篡改、零压行、零隐藏脚本与零特判 |
| [`exp_b/AUDIT-V3.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/AUDIT-V3.zh.md) | **`Exp B` v3/v4 反作弊审计（v3 已撤回）** | **v3 `CONDITIONAL-PASS` 已 `RETRACTED`**；同步更新至 **`v4 P0-Hardened`** 实测指纹与自检（`S2-B: TRIGGERED`，独立重审见 [`33`](../../../history/design-archive/nature-of-wen/33-stage2-p0-reaudit-astra.zh.md) 维持 `HOLD`） |
| [`exp_b/SURFACE-SPEC.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/SURFACE-SPEC.zh.md) | **原生 `.wenv5` 表层语法与往返规范** | [`surface_wen.py`](../../../history/design-archive/nature-of-wen/exp_b/surface_wen.py) + [`tb1_tb3_examples.wenv5`](../../../history/design-archive/nature-of-wen/exp_b/tb1_tb3_examples.wenv5) 同步 v4 域锚点/分支/不变量语义；`16/16` 正向往返、`33/33` 负向闭锁（`0` 丢句、`0` 裸 `assert`、`0` 浮点） |
| [`exp_b/M-AUDIT-KIT.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md) | **Exp B 人工审计盲测计时表与核对单** | 保持 `M_AUDIT = PENDING_REAL_HUMAN_TIMING` 严禁造假；配套 [`record_m_audit.py`](../../../history/design-archive/nature-of-wen/exp_b/record_m_audit.py)（`--self-test` 已同步 v4 `473/120`、`480/143` 全过，文档待同步） |
| `exp_d/` *(已退役)* | **Exp D 前瞻性执行与裁判工具链（已退役）** | 随 `28` 一并于 2026-12-18 从活跃路径移除（快照保存于 `refs/salvage/retired-exp-d-20261218`）；历史审计中的相关引用仅作背景存照 |
| [`30-wen4-vs-v5-disposition.zh.md`](30-wen4-vs-v5-disposition.zh.md) | **《文 4.0》与 V5 工程处置与收敛矩阵** | 依据 live 账本（`84/172`、`368/4,038`、`27` 桥 `3/6/16/2`、`5` 零公理定理、`L4` 双 WASM）将 `wen/` 全栈划为 `(A)/(B)/(C)` 并定 `Exp D PASS/DEFEATED` 双分支 |
| [`31-stage2-closure-audit.zh.md`](../../../history/design-archive/nature-of-wen/31-stage2-closure-audit.zh.md) | **Stage 2 收口总审计与验证门禁报告** | **裁决：`HOLD`**——冻结指纹一致且 8 项聚焦检查全过，因 Astra `5 P0 / 10 P1`、`M_AUDIT` 待实测与共享 `formal/` 并发脏改冲突暂不解冻 Exp D |
| [`32-stage2-astra-review.zh.md`](../../../history/design-archive/nature-of-wen/32-stage2-astra-review.zh.md) | **Stage 2 收口独立红队审查（Astra High）** | `cx -m astra -e high --fresh` 独立核验裁定 **`HOLD`（`5 P0 / 10 P1 / 2 P2`）**：Lean 12 定理数学子集成立，Exp B 存在 `P0-01`..`P0-04` 绕过与 V5 §2.6 `P0-05` 过强 |
| [`33-stage2-p0-reaudit-astra.zh.md`](../../../history/design-archive/nature-of-wen/33-stage2-p0-reaudit-astra.zh.md) | **Stage 2 P0 修复独立红队重审（Astra High）** | `cx -m astra -e high --fresh`（`01a28404`，`455s`）重审维持 **`HOLD`**：`cost_counter.py`/`d_ledger.py` SHA-256 不变，`P0-01`..`P0-05` 均为 `PARTIAL`（尚余具体反例与 `P0-05` 蕴含方向误述），`S2-A` 撤回为 `UNVERIFIED`，`S2-B: TRIGGERED`（`R_LOC=473/120`, `R_SPEC=480/143`），`runner.py --self-test` 复现下游回归 |
| [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md) | **Exp B2 · Option A+ Lean 内核对称对照实测** | 对接 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) 去除 Python 正则，报告 `26/26` 用例 + `10/10` 单测全过、`R_LOC_engine = 1172/185 (~6.33x)`、`R_SPEC_combined = 459/103 (~4.45x)` 触发 `S2-B`（[`34`](../../../history/design-archive/nature-of-wen/34-option-a-plus-astra-audit.zh.md) 核验冻结 `exp_b` 哈希未改，因正例错绑与对称/语义缺口裁定维持 `HOLD` 并撤回 `S2-A: CLEARED`） |
| [`34-option-a-plus-astra-audit.zh.md`](../../../history/design-archive/nature-of-wen/34-option-a-plus-astra-audit.zh.md) | **Option A+ 独立红队审计（Astra High）** | `cx -m astra -e high --fresh`（`01a2843e`，`535s`）+ 全量聚焦实测裁定 **`HOLD`**（`5 FIXED / 8 PARTIAL / 4 OPEN`）：V5 `P0-05`/`P2-01` 与 `exp_d/runner.py` 合成 Lean 已修，`cutover_verify` `14/14 PASS`；`PhiExport` 分支证明/`abbrev`/`let rec`、`exp_b2` 正例错绑与 `slot_ref=""` 漏驳、`exp_d/arms.py` `RefResolver` 仍未闭合，`S2-A` 撤回为 `UNVERIFIED`，`S2-B: TRIGGERED`（`M_AUDIT` 待实测） |
| [`35-option-b-convergence.zh.md`](../../../history/design-archive/nature-of-wen/35-option-b-convergence.zh.md) | **Option B 收敛架构与瘦身 `ΔΦ` 综合报告** | 确立 **Option B（`PhiExport.lean` + 硬化 `D-Ledger`）**为现行基准主干，瘦身 `ΔΦ`（`d_phi.py`，`450 M_LOC`）作待 `M_AUDIT` 终裁的可选插件；`exp_b2` 实测 `36/36` 全匹配 + `14/14` 单测 `OK`，View A（`48/35` / `322/163`）与 View B（`272/129` / `2576/1011`）均未触发 `S2-B`（`S2-A: CLEARED`，`M_AUDIT` 待实测 `PENDING_REAL_HUMAN_TIMING`） |
| [`36-dual-track-astra-audit.zh.md`](../../../history/design-archive/nature-of-wen/36-dual-track-astra-audit.zh.md) | **双轨收敛独立红队终审（`ASTRA_SKIPPED_QUOTA_PAUSE` · `fresh-ro-auditor` + 实盘复核）** | **`ASTRA_SKIPPED_QUOTA_PAUSE`** + **`CLAUDE_CLI_BLOCKED_BILLING`**（均已按规避让）；全新只读节点 `fresh-ro-auditor`（默认型号，零改零跑）+ 8 项聚焦实测全 `0`（`cutover_verify` `14/14 PASS`、`exp_c` `59/59 PASS`、`exp_b2` `36/36` & `14/14`、`exp_d` `17/17`）：`34` 项收敛为 **`11 FIXED / 6 PARTIAL / 0 OPEN`**；裁决 **`exp_c` `PASS`**、**Option B `CONDITIONAL-PASS`**、**瘦身 `ΔΦ` `HOLD`**（待补未入表槽位 `999` 校验、`DomainAnchor` 语义、`PhiExport#L402` 结论归约与 `M_AUDIT`）、**`exp_d` 解冻 `HOLD`**（`freeze_cutoff_t.py` 仍锁 `exp_b` 且 `schema.py` 裸路径可绕过 `HEAD` 排除） |
| [`exp_theory/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md) | **Exp E1/E2 · 无神谕生成与高维 1D 聚焦可证伪实证** | 纯 stdlib + `Fraction`（AST 强制零 `states`/`unsafe_states` 偷看、E2 独立随机初态、零 `float`/裸 `assert`）：E1 `M_Genesis` `3/3 (100.0%)` 分离（`disc=2`, `prod=0`, `1/2` 步数压缩, `EnvC/D` `REQUIRES_EXOGENOUS_SENSOR`）；E2 `R5` `180/180 (100.0%)` vs `R1` `0/180`、`R2` `83/180`、`R3` `54/180`（`9` 格 `B^(T*-1) < 2^d`）、`R4` `5/180`；`unittest 6/6 OK` |
| [`37-deep-theory-genesis-and-focusing.zh.md`](../../../history/design-archive/nature-of-wen/37-deep-theory-genesis-and-focusing.zh.md) | **原问深水区阶段收口：无神谕算子生成与高维 1D 聚焦** | 对接 [`OperatorGenesis.lean`](../../../formal/Dao/Core/Communication/OperatorGenesis.lean)（`0` 公理 `Init`-only `16` 条 `#print axioms #[]` 定理）与 [`exp_theory/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_theory/RESULTS.zh.md)，阶段闭合 §五 三问，确立 `M0` 最小三项硬契约、诚实边界与只读红队 `CONDITIONAL-PASS → P1 全修复` 回执 |
| [`38-native-m0-implementation.zh.md`](38-native-m0-implementation.zh.md) | **原生 `M0` 最小动态心核实现：`daoli-wen-m0`** | Route A 复用 [`daoli-wen-ti/li/dong/skin`](../../../wen/crates/daoli-wen-dong/src/lib.rs)（零第 5 判型器、守 `STOP-5`），落地 `#![no_std]` 四模块（`stream`/`genesis`/`focusing`/`reality`），经只读红队审计查出 `2 P0 / 5 P1 / 2 P2` 后全数清零，最终 `m0_gates` **`26/26 PASS`** + `m0_demo` 端到端实跑（含 `sup.cone` `Wall::YAN` 与 `Wall::YUAN` 失败重开 `ReopenedQue`） |
| [`39-native-m1-live-loop.zh.md`](../../../history/design-archive/nature-of-wen/39-native-m1-live-loop.zh.md) | **原生 `M1` 活闭环与不可信草稿桥** | 落地 `#![no_std]` `receipt_io` + `evolve_on_collision`（雪蟹 `28000/2477` `ReopenedQue` → `解字` → `开维` → `Delta::Tui` 退役 → 中英 `unit_to_wenz` → `abstract_posits` + `daoli-wen-referee` `daoli-kernel-v2`）、`wen_m0` CLI 及 [`mirror/m0_draft_bridge.py`](../../../mirror/m0_draft_bridge.py) 管道门禁；`daoli-wen-m0` `36/36 PASS` + `test_m0_draft_bridge` `10/10 OK` |
| [`40-phi-min-absorption-and-adjudication.zh.md`](../../../history/design-archive/nature-of-wen/40-phi-min-absorption-and-adjudication.zh.md) | **`ΔΦ_min` 形式闭环、吸收压力测试与轻量实证裁决规程** | 形式定格（[`CrossModelTransfer.lean`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L209-L245) `#[]` `groundingIffUniversalTransfer`）；`exp_b2` Group B/C 诚实吸收至 `M1`/`M3`/`M4`、`d_phi.py` 剥离至 `298 M_LOC`/`119 units`（`36/36`：`6/24/6`）；[`lean_obligations.py`](../../../mirror/verifiers/lean_obligations.py) 统一 `evaluate_delta_phi_min` + `MIR-RRI-2` `0/7` 预检反误报；原生 [`reality.rs`](../../../wen/crates/daoli-wen-m0/src/reality.rs) `#![no_std]` `ask_grounded_in_domain`（`+136/-0`，`m0_gates` `31/31`）；定格 `PRW-Φ` (`N=12..20`) 内部裁决门槛（`M_AUDIT` 暂缓） |
| [`41-nondet-noisy-bounded-sync.zh.md`](../../../history/design-archive/nature-of-wen/41-nondet-noisy-bounded-sync.zh.md) | **非确定/带噪/有界域 1D 串行同步与决前探针充要理论** | [`NondetSerialSync.lean`](../../../formal/Dao/Core/Communication/NondetSerialSync.lean)（严格 `#[]` 零公理 `85` 声明）：`RelSyncedOn ↔ NonVacResetsOn ↔ BeliefResetsOn`（还原 `syncedIffJointReset` 并闭合 `21#L124` 死枝空真反例）、精确商同步 vs 非传递容差 `NatNear 1`、`t₀ + ws.length + reserve ≤ deadline` 充要界、`ProbeCertifiesSplit ↔ Common ∧ DisjointReportSupport` 与 `PreCutProbeResolves ↔ Common ∧ probeSafe ∧ Response.Shared`，及同态 `Nat × SyncBody` 三连见证；通过只读原生审阅与静态门禁 |
| [`42-native-m2-usable-and-prw-phi.zh.md`](../../../history/design-archive/nature-of-wen/42-native-m2-usable-and-prw-phi.zh.md) | **原生 `M2` 通用化可用落地与 `PRW-Φ` 裁决台账** | Route A 落地通用文件/工作区版 [`daoli-wen-m0`](../../../wen/crates/daoli-wen-m0/src/lib.rs) + `wen_m0`（`ask`/`explain`/`evolve`/`workspace`、有符号 `i64` 域包、哈希漂移转 `Stale`）、[`mirror/m2_refresher.py`](../../../mirror/wen/m2_refresher.py)（4 适配器刷新 + Rust 逐字节摘要 + `TR2 L5` 第二域 `.wenz` 闭环）、[`mirror/prw_phi.py`](../../../mirror/calculators/prw_phi.py)（`0` 行空台账 [`prw_phi_ledger.jsonl`](prw_phi_ledger.jsonl)）及 `mirror` CLI/MCP 入口；只读 `verifier` 签收（`0 P0 / 0 P1`）、Cargo `47/47`、联合 Python `118/118`、静态切面 `14/14` |
| [`43-m2-workbench-prw-kit-and-rri3.zh.md`](../../../history/design-archive/nature-of-wen/43-m2-workbench-prw-kit-and-rri3.zh.md) | **统一《文》工作台、`PRW-Φ` 首批 5 例入组包与 `MIR-RRI-3` 前瞻脚手架** | 落地 [`mirror/wen_workbench.py`](../../../mirror/wen/workbench.py)（`snow-crab`/`tr2-overclaim`/`tr2-act-split` 一键检查、`pre-cut` 双门控及 Web UI/CLI/MCP 统一接入）、[`prw_phi_intake`](prw_phi_intake/README.zh.md) 5 例零虚构计时入组包（`prw_phi_ledger.jsonl` 保持 `0` 行），以及 [`MIR-RRI-3`](../../../empirical/mirror/real-repo-incidents-v3/PROTOCOL.md) 真正前瞻盲锁与 `nanoda_bin` 评测脚手架；只读 `verifier-2` 签收（`0 P0 / 0 P1`）、Mirror `85/85`、`MIR-RRI-3` `7/7`（后续前瞻实跑已判负 `DEFEATED`，`G2` 良性误报 `6/25`，见 [RESULTS.md](../../../empirical/mirror/real-repo-incidents-v3/RESULTS.md)。） |
| [`44-m3-wen-unification-and-formal-closure.zh.md`](../../../history/design-archive/nature-of-wen/44-m3-wen-unification-and-formal-closure.zh.md) | **原生 `M3`、`30/30` 跨核桥、Phase C-1 减负与形式化深水区收口** | 补齐最后 3 座 `stable_list` 跨核桥（`23/23`、`30` 桥 `#[]`）；CI/默认运行器对 `daoli-wen4-exec` 实施 Phase C-1 降级并晋升 `daoli-wen-m0` + `daoli-verdict-wasm`；[`daoli-wen-m0`](../../../wen/crates/daoli-wen-m0/src/governance.rs) 落地 `#![no_std]` `SovereignGovernance` 状态机及 `gov-status`/`gov-step`/`cover-check`/`genesis-probe`；[`mirror/m3_proposer.py`](../../../mirror/wen/m3_proposer.py) 与工作台打通 CLI/MCP（10 工具）/Web UI 及实机联跑；[`AdaptiveSerialSync`](../../../formal/Dao/Core/Communication/AdaptiveSerialSync.lean)（`180`）、[`EndogenousLockIn`](../../../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)（`132`）与 [`MultiAgentCoSelection`](../../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean)（`302`）严格 `#[]` 零公理入核，经双路只读审阅 `0 P0 / 0 P1` 并通过 `Axioms.lean`（`3457 jobs`）与 `core-isolated`（`70 jobs`） |
| [`45-elegance-convergence-m3-loop-and-formal-10.zh.md`](../../../history/design-archive/nature-of-wen/45-elegance-convergence-m3-loop-and-formal-10.zh.md) | **形式化脊柱 `10/10`、Phase C-2 归档、三端治理差分锁、M3 可用闭环与零 GPU 实证收口** | [`SelfReferenceBoundary`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)（Q2 `#[]`）与 [`ProbAdaptiveSync`](../../../formal/Dao/Analysis/Quotients/ProbAdaptiveSync.lean)（Rank-1 TV 对话界）补全脊柱；[`SovereignGovernanceExec`](../../../formal/Dao/Alignment/Governance/GovExec.lean)（`#[]`）+ `governance.rs` + [`sovereign_governance.py`](../../../mirror/sovereign_governance.py) 实现 `38` 场景/`272` 步三端逐位一致；Phase C-2 将 `daoli-wen4-exec`/`wen4-kernel`/`wen4-compiler` 归档入 `wen/history/wen4-archive/` 并解耦 `daoli-wen4-goal`；模块化 `wen_m0.rs` 与 `wen_workbench_m3.py` 并落地不可信提议器实机演化闭环；收回 `Q4`/`Q5`/`MIR-HW-P1`，落地零源码 `SZZ-strict` `l5-oss-commit-split-v2`（`280 KiB`）+ [`OssCommitSplitBridge`](../../../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean)（`#[]`）（后经独立审阅查出 P0 缺陷，v2 外部宣称已隔离为 `QUARANTINED`，桥已迁入 `DaoQuarantined`），并将旧实证离线健康红灯由 `11 → 1` |
| [`46-q2-native-def-graph-audit.zh.md`](46-q2-native-def-graph-audit.zh.md) | **`Q2` 全量原生 `.wenz` 与 `formal/Dao/` 定义依赖图实证审计** | [`audit_native_def_graph.py`](../../../wen/scripts/audit_native_def_graph.py) + [`native_def_graph_audit.json`](../../../wen/spec/native_def_graph_audit.json)（SHA-256 锁定 + `9/9` 单测）：实测全量 `5` 份 `.wenz`（`31` 单元、`1,097` 声明、`1,275` 命名符号、`44` 零依赖基元）剥离归纳自身递归后 **`0` 非归纳自环、`0` 多节点强连通分量、`15` 层严格良基**（`max_rank = 14`），且 `107` 份 `formal/Dao/` 模块导入 DAG 严格无环 |
