# 《文》的基础审计与概念重构审阅（Codex Astra Independent Deep Review）

> **日期：** 2026-12-17  
> **角色与范围：** Wave 5 独立只读深度审阅（严格隔离：未读取 [`docs/design/nature-of-wen/`](./) 下 `11-*` 至 `14-*` 同级文件；未新建 `.lean` 文件，未修改任何代码或其他文档，未执行 `git add` / `git commit`）。  
> **调用命令：** `cd /Users/ren/theories && cx -m astra -e high --fresh`（通过标准输入传入只读审阅指令）  
> **实际模型与推理档位：** `gpt-6.3-astra` / `high`（`sandbox_mode="read-only"`）  
> **Session ID：** `01a2830f-435e-7783-893f-e3f5497bdbd2`  
> **耗时与用量：** `540s`（`9m1s`），`1351.3k tokens`，`17 cmds`  
> **运行日志目录：** `/Users/ren/.cache/cx/runs/20261217-151222-45187`  
> **工作区基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`（与 [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md#L5) 第 5 行声明的 `cda2dfaf772f415799b5e4df4ab0b5d9b26f8e1b` 不同）

---

## 第一部分 · Codex Astra 原文完整审阅报告

# 《文》的基础审计：什么应当统一，什么必须分开

## 一、先说裁决

Ren 的批评成立。**现有蓝图修正了不少错误的信任边界，却仍然没有完全修正《文》对自身研究对象的理解。**

它已经知道不能把一句话的证明、现实依据和执行结果混为一谈。但它仍然倾向于将这三件事分别交给三个系统，再通过标识、回执和检查器把它们接起来。三个系统究竟在什么意义上描述同一件事，尚无足够强的数学约束。

我的裁决是：

**选择 Foundation III。保留 `KERNEL-0` 作为证明演算的极小受信基础，将过程、观察和容许经历提升为《文》的一等语义基础。两者通过唯一的、有类型的 `Interpretation` 契约相接。**

同时有三项限定。

- 双原始基础指两种不同的语义责任。无需发明第二套逻辑，也无需扩大 CIC 受信核。
- `契` 与 `责` 必须具有独立的规范语义。它们可以用上述基础表示，却不能从动力学事实中自动推出。
- Foundation III 这个名称本身没有防分裂能力。真正起作用的是一组强制执行的语义保持条件。如果 Foundation I 完整实现了这些条件，它在语义上已经成为这里所说的 Foundation III。

我建议撤回蓝图的「四层正交架构」作为本体裁决，保留它作为工程分工参考。

---

## 二、审阅依据与证据等级

以下简称均对应本次实际读取的文件，后文行号以当前工作区为准。

| 简称 | 文件 |
|---|---|
| A | [`AGENTS.md`](../../../AGENTS.md) |
| B | [`docs/design/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md) |
| K | [`docs/design/wen-unification/KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md) |
| O | [`docs/design/wen-unification/ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md) |
| S | [`formal/Dao/Core/SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) |
| F | [`formal/Dao/Core/FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) |
| C | [`formal/Dao/Core/Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean) |

本次也核对了相关的 [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)、[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean)、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)、两条 Lean bridge 及两份保真台账。

当前工作区 `HEAD` 是 `980210efc5a2c1e5b4e70a393bd85db56e00ddbb`，与蓝图 L5 声明的基线不同。以下涉及现役代码的判断限于实际读取的材料。

我会区分三类结论：

- **原文已有**，可以直接找到定义、定理或设计承诺。
- **审阅推论**，由这些定义推出，部分附有手算反例。
- **设计建议**，本次提出，尚未形式化。

---

# 三、蓝图的根本问题在哪里

## 3.1 `3+1` 混合了四种不同的分类依据

B L21–50、L84 将整体分为四层。

| 蓝图层级 | 实际分类依据 |
|---|---|
| Layer 1 · `KERNEL-0` | 什么代码值得信任 |
| Layer 2 · `.wen1`、`WIR-1`、`证/懂/说` | 人如何表达、系统如何展开与搜索 |
| Layer 3 · `ApplicationRecord`、回执、`Cut` | 现实适用性、知识更新、行动与治理 |
| Layer 4 · `mirror/` | 信息来源与人机交互方式 |

这些分工有工程价值，但没有正交性。

例如，一次 `Cut` 同时具有以下性质：

1. 它有可形式化的前置条件。
2. 它改变某个世界状态。
3. 主体只能依据当时的观察决定是否执行。
4. 它涉及授权和责任。
5. 它可能暴露于自由文本界面。

同一个动作横跨四层。把它放在某一层，并不能决定另外几层必须保留它的哪些性质。

更严重的是，Layer 2 和 Layer 3 分别拥有动力学的一部分。前者拥有 `WorldToken`、`ScopedCharts` 和 `Trace`，后者拥有现实动作状态机、回执失效与历史传播。

**蓝图还没有给出一条共同的过程语义，使这两套动力学成为同一过程的不同观察或实现。**

这会成为下一次分裂的起点。

---

## 3.2 极小 CIC 核值得保留，但它不能独自定义整个《文》

K 已经比蓝图的概括更接近正确方向。

- K L15–30 区分判型、准入与身份，提出设定和前提的开闭关系。
- K L143–149 将过程、执行、迹、前提及判定程序放入普通库定义。
- K L159–164 将应用解释为带类型的代入。
- K L202、206–208 明确提出库自身也是步进机，并区分有限经历与保持不变的性质。

尤其是 K L208：

> 两者长在同一台机上，但不是同一个算子的两个实例。

这里已经抓住关键区别。

一条证明可以证明某台机器具有某种性质。一台机器也可以执行一个证明检查器。这两件事之间存在严格的数学联系，但它们回答的问题不同。

O L28–42 提出的统一判断

$$\Gamma\vdash p:C$$

足以统一大量证明、前提、应用、解释和搜索问题。

然而，如果把 O L40 中「辨认前置条件，就是运行」读成一般性的语义等同，就走得太远了。

给定

$$p:\mathrm{Enabled}(s,a)$$

仅说明在模型中存在一个允许的后继。它没有告诉我们：

- 现场是否真的处于 $s$；
- 动作是否已经发出；
- 环境最终选择了哪个后继；
- 操作者是否有权实施；
- 已发生的效果是否已经被观察到。

[`formal/Dao/Core/Unfolding.lean` L23–37](../../../formal/Dao/Core/Kernel/Unfolding.lean#L23-L37) 中的实际定义对此非常清楚。

```lean
structure Process (State : Type u) (Action : Type v) where
  step : State → Action → State → Prop
```

`Enabled` 是存在量化，`Trace` 是满足步进关系的有限经历。

**可以证明一条迹是容许的，与取得这条迹确实发生过的根据，是两个判断。**

这也是我选择双原始语义基础的首要原因。

---

## 3.3 `WIR-1` 可以存在，但现在拥有过多独立语义权力

B L129、140–149 提出了很好的局部机制。

- 词元必须有去向。
- `CoverSite` 处理交叉覆盖。
- `ScopedCharts` 处理嵌套试探。
- `WorldToken` 约束世界资源的使用。
- 最终降落为 `Prelude-0` 的普通项。

问题在于蓝图把这些关系描述为「降落」，却没有规定降落必须保持什么。

至少需要区分三句话：

1. `WIR-1` 程序通过了静态检查。
2. 从它生成的 `Trace` 在某个 `Process` 中成立。
3. 宿主实际执行的每一步都对应这个 `Process`，且产生了与原程序相同的可观察结果。

现有规格主要约束前两句。第三句仍然敞开。

O L85–88 已经记录过同类事故。C09 在输入 `(10, 2)` 上，实际运行得到 `4`，核里认证的函数得到 `10`。O L210 又明确指出，若运行函数认证错了，信念更新也会在错误的过程上进行。

K L202、240 其实已经要求「可观察的步与结果保持」以及源、迹、全函数、编译后执行四处同值。

**蓝图在这里反而退了一步。** B L402–414 的验收重点是 `FaceId`、覆盖率、语法和反例族，缺少对实际执行语义保持的同等强制要求。

建议将 `WIR-1` 限定为一种具有明确解释的中间表示。它可以方便执行和分析，不能自行决定《文》的第二套含义。

---

## 3.4 `ApplicationRecord` 解决了身份问题，尚未解决应用问题

这是我认为最危险的缺口。

B L175–191 给出的结构是：

```text
ApplicationRecord {
  law_face
  law_root
  world_target
  bridge_posits
  receipt_links
  validity_window
  status
}
```

这些字段足以做追踪，还不足以说明：

**为什么这条定理的类型，经过这些桥设定之后，恰好能推出这一条现实主张？**

特别是 B L191：

> 必须由人或 AI 在建立 `ApplicationRecord` 时显式登记为 `BridgePosit`（漏列则因缺失桥设定，应用状态自动停在 `未`）。

这里预设了一个尚未建立的能力。

系统凭什么知道漏列了什么？

假设原律依赖三个条件，应用者只登记其中两个，并给这两个都提供了有效回执。若不存在一份独立给定、可检查的完整应用义务，系统连第三个槽位的存在都看不见。

因而必须区分：

- **已知义务的缺失**，可以机械发现。
- **解释本身遗漏了现实相关因素**，通常无法仅凭登记表发现。

前者需要类型与证明。后者需要反例、独立建模、经验检验与持续可修正性。

A L31–41 对这个错误已有直接警告。我们很容易替系统准备好原想解释的能力，然后把系统的成功当成那项能力已经形成的证据。

---

## 3.5 `Check` 与 `Bind` 必须分开，但要分清究竟是哪种绑定

在指定五份原文中，我没有找到作为完整基础接口正式定义的 `Check` / `Bind` 二元体系。以下使用这两个名称表达审阅所需的语义区别，不把它们冒充已有实现。

至少有三种判断。

| 判断 | 问题 | 所需证据 |
|---|---|---|
| `Check` | 给定前提后，结论是否成立？ | 判型、推导、反驳或其他核验见证 |
| `Bind` | 当前对象如何对应这些变量、谓词和前提？ | 有类型的代入、模型对应及其适用依据 |
| `Commit` | 某主体是否据此承担承诺或实施动作？ | 权限、明确选择、有效时点与实际事件 |

其中，形式系统里的 `Bind` 可以是普通的代入，K L159–164 已经说明了这一点。

现实中的 `Bind` 还多出一项责任。它必须说明现实对象、测量口径和形式载体之间的对应凭什么成立。

`Commit` 又增加了独立的规范问题。

例如，我可以：

- 检查一条渔业定理；
- 承认它适用于某片海域；
- 仍拒绝批准某个捕捞方案。

以上三种状态完全相容。

如果把后两者都塞进 `UseId` 的 `Active`，便丢失了这种区别。

---

## 3.6 `FaceId / RootId / UseId` 三分值得保留，但身份不能代替语义

B L86、113–123 对同面多根和精确依赖的修正是实质进步。

我赞成保留：

- `FaceId`，公开陈述及计算契约。
- `RootId`，具体证明和选定的依赖实现。
- `UseId`，某一次有范围的应用。

但还有四处需要修正。

### 第一，`posit_cone` 只能回答形式依赖

K L107–113 的定义非常明确，它是类型和证明体沿引用图计算出的设定集合。

它可以精确描述这条证明引用了哪些设定。它不能穷尽载体的现实含义、建模选择和测量条件。

空依赖锥只意味着相应的形式判断是纯的。

### 第二，同面不自动意味着行为可替换

B L117 已经限制隐藏非命题定义共享多根，这是正确的。

但「已有等价证明」仍须明确等价于什么。当前输出相等、所有后续输出相等、所有决策后果相等，是强度不同的要求。

后文会用 [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean) 给出可直接采用的判据。

### 第三，`UseId` 的不可变性与 `status` 的变化存在冲突

B L176–187 一方面要求不可变 `UseId`，另一方面将 `Active | Reopened | Retired` 写入记录本身。

需要拆成两个不同的对象：

- 不可变的应用声明与当时依据。
- 某个时刻根据新事件计算出的应用状态。

否则要么身份不断变化，要么同一个身份悄悄改变内容。

### 第四，三把钥匙的保证范围不能混写

B L54 称三把钥匙直读同一份字节，并给出极强的可靠性承诺。但 B L120–123 实际只有前两把直接检查规范字节，第三把检查导出后的 Lean。

K L118–119、180–190 已经明确指出 Lean 对应只支持一个方向，而且与手写 `formal/Dao` 的语义对应还需要另一份证据。

因此应分别记录：

1. 同字节双核接受。
2. Lean 导出接受。
3. 与目标数学结构的对应。
4. 源陈述保真。
5. 执行及现实应用保真。

任何一项都不能凭另一项自动获得。

---

## 3.7 `FaceId` 敏感性被误用为一般语义保真判据

B L152、403、414 规定语义变异后必须改变 `FaceId` 或报错。

这是很好的负面检验思路，但作为普遍要求会误伤正确设计。

以下情况就应该区别处理。

| 改动 | 应当改变的对象 |
|---|---|
| 修改定理中的实质前提 | 通常是 `FaceId` |
| 换用另一份证明 | `RootId` |
| 改换现实目标海域 | `UseId` 或解释实例 |
| 更换回执数据集 | 证据快照与应用状态 |
| 改变某动作的授权主体 | 授权或承诺记录 |
| 等价改写语法或变量名 | 可以保持原有语义身份 |
| 修改影响后续行动的观察窗 | 过程或解释身份，视其是否进入公开规格而定 |

还有一个更根本的问题。

错误的翻译器可以把每句源文都映射成不同的、与原意无关的真命题。它对源文变异百分之百敏感，仍然百分之百不保真。

O L78–81 已记录独立目标解码器与展开器共同读错的历史教训。

所以 `FaceId` 变化只是反例搜索的一种方法。真正的目标应是**源文中每一项有意义的区别，都在对应语义中得到解释，并在它应当影响的判断上产生相应影响。**

---

# 四、两个端到端案例已经暴露了语义断裂

蓝图 B L243 声称用两个案例证明 Layer 1–4 接口零断层。

这两个案例恰好提供了反证。

## 4.1 案例一的传感器已经互相矛盾

B L259–263：

```text
span North [0..2] => fun i => eqNat i 0 || eqNat i 2
span South [1..3] => fun i => eqNat i 1 || eqNat i 3
overlap North ∩ South on [1..2] glue ?h_sensor_agree
```

直接计算：

| 位置 | North | South |
|---|---:|---:|
| 1 | false | true |
| 2 | true | false |

即使采用右端点不包含的区间约定，位置 1 已经不一致。

[`formal/Dao/Core/CoproductAndCovering.lean` L572–576](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 对 `CompatCocone.overlapAgree` 的实际要求是重叠处逐点相等。

因此，对于这里指定的两个截面，`?h_sensor_agree` 已有明确反例。它不能仅作为一个尚待未来填入的普通洞处理。

这里应当分别输出：

- 指定截面的重叠相等命题，`悖`。
- 依赖该相等命题的现实应用，暂停。
- 不依赖它的纯 `闭蕴破证` 定理，继续成立。

若 `localValid` 还允许别的局部截面，以上反例也不能自动提升成整个 `CoverSite` 的 `¬ GlobalGlue`。必须说清反驳的是哪个对象。

### 同一案例还出现了类型错配

B L265 给出的状态类型为：

```text
ScopedState (Prod Bool Bool) Bool
```

B L268 却使用 `save id`，L274 又直接调用 `pushPopRollbackExact`。

S L347–351 的该定理要求：

```lean
(st : ScopedState S S)
```

在这里 `S = Bool × Bool`，帧类型必须同样为 `Bool × Bool`。

若帧只有一个 `Bool`，则没有办法用 `id` 保存任意二比特状态。即便改用 S L331–343 的 `pushPopRestoreExact`，仍须提供：

$$\forall s,\;\mathrm{restore}(\mathrm{mkFrame}(s))=s.$$

四个可能状态不能无损地注入两个帧值。

这说明该实例按字面尚不能通过其引用的回滚定理。

更重要的是，B L276、284 对带洞 `cut` 的行为还需要明确区别。可以形成条件计划，不可因此产生已获准执行的现实动作。

---

## 4.2 案例二把两种不同的渔业模型接成了一条推论

这是本次审阅最重要的具体发现。

B L299–310 试图从 `BayTraj.balance` 的非负补充条件，接到 `harvest ≤ regenGain` 与长期可持续性。

但实际 Lean 文件中存在两层不同的模型。

### 模型 A：一般轨迹 `BayTraj`

[`formal/Dao/Alignment/MultiSeasonRegen.lean` L99–110](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L99-L110)：

```lean
structure BayTraj where
  stock : Nat → Nat
  harvest : Nat → Nat
  regen : Nat → Nat
  harvestLe : ∀ k, harvest k ≤ stock k
  balance : ∀ k, stock (k + 1) =
    (stock k - harvest k) + regen k
```

此处 `regen` 是任意非负补充序列。它可以包括外源补充。

### 模型 B：具有繁殖门槛的 `FisheryParams`

同文件 L230–249 的 `stepStock` 规定：

- 收获后达到 `broodMin` 才发生补充；
- 补充受 `regenCap` 限制；
- `harvest` 是恒定需求量；
- 低于繁殖门槛则没有补充。

真正的长期可持续性充要条件位于 L380–384，`multiSeasonSustainabilityIff`。

在正性和初始范围条件下：

$$\begin{aligned}
&\forall k,\;\mathrm{floor}\leq \mathrm{stockAt}(p,k)\\
\iff{}&
\mathrm{broodMin}+\mathrm{harvest}\leq\mathrm{initStock}\\
&{}\land
\mathrm{harvest}\leq\mathrm{regenGain}.
\end{aligned}$$

蓝图中那句「只要 `harvest ≤ regenGain`」本身就少了一个必要条件。

### 一个无需现实数据的反例

取：

```text
initStock = 6
regenCap  = 10
broodMin  = 5
harvest   = 2
regenGain = 2
floor     = 5
```

满足 `harvest ≤ regenGain`。

第一季捕完剩下 `4`，低于繁殖门槛 `5`。根据 `stepStock`，下一季存量为 `4`，已经跌破 `floor`。

这个反例由原定义直接手算得到，未经新增 Lean 编译。

**即便所有观测回执完全有效，蓝图记录的那些前提也不足以推出它所写的长期结论。**

而且 L429–447 的 `toBayTraj` 给出的是从特殊动力学到一般轨迹的映射。反方向并未由此建立。

### 雪蟹案例还有两处需要分开

B L313 同时宣称年份口径未对齐，L314 又据此判 `bp1 = 悖`。

如果同一组跨年数据的对应确实依赖尚未建立的 `bp2`，便需要：

- 暂停对目标现实对象的无条件反驳；
- 或给出独立证明，说明所有容许的年份对应下都违反目标约束；
- 或明确交付「在指定年份映射下，约束被驳倒」的条件性结果。

另据 B L314 自身列出的数字：

$$1400/123.85\approx11.304$$

而

$$1276.15/123.85\approx10.304.$$

总存量下降倍数与未建模净损失倍数相差整整一个累计捕捞量。若要判断 `bp3` 的容差，就必须固定究竟比较哪个量。

这里仅核对蓝图给出的算术及推理关系，未独立重跑生态数据。

### 为什么这比一个文档错误严重

因为错误恰好穿过了蓝图最重视的接口。

它可以拥有正确的定理身份、真实的测量数据、有效的内容哈希、完整的回执记录，仍然把一个较弱模型的条件用来支持另一个较强模型的结论。

这正是 `Interpretation` 必须解决的事。

---

# 五、《文》应当具有怎样的拓扑与动力学图景

以下给出我的设计建议。这里的「完整」限于受控表达、证明、过程、观察、现实应用和承诺这一组问题。

我没有证据声称这是语言、智能或世界的一切不可约结构。

## 5.1 先把研究对象说清楚

我建议将《文》理解为：

> **一种使不同主体能够在不同时间、不同观察条件下，表达、传递、检验和修正其判断与行动依据的系统。**

一句话写下来，至少会涉及四种不同的问题。

- 它说了什么，凭什么成立？
- 它描述什么可能发生的事情？
- 谁能根据什么经历知道这件事？
- 谁据此作出什么承诺，有什么权限，又承担什么后果？

相应地，最小的工作分类可取四个语义方面。

| 方面 | 基本对象 | 判断 |
|---|---|---|
| 理 | 类型、命题、前提与证明 | 什么能从什么推出 |
| 事／流 | 状态、动作、转移和经历 | 什么能发生、怎样接续 |
| 验 | 观察、历史、容许轨迹与证据 | 凭当前所知能分辨什么 |
| 契／责 | 主体、立向、权限、承诺与归属 | 谁能决定、谁承担、谁可修正 |

这是四种需要分别保持的区别。它们可以共用同一套数学表示。

其中，`理` 与 `事/验` 构成两个主要语义基础。`契/责` 在其上引入独立给定的规范参数和相应事件。

---

## 5.2 理：带境的判断

沿用 O L28–38 与 K L155–172：

$$\Gamma\vdash p:C.$$

其中：

- $\Gamma$ 是允许依赖前项的类型望远镜；
- $C$ 是要断言的命题或类型；
- $p$ 是满足它的项。

给定一个代入

$$\sigma:\Delta\longrightarrow\Gamma$$

应有：

$$\Delta\vdash p[\sigma]:C[\sigma].$$

部分代入留下没有解决的义务：

$$\Delta\vdash p':\prod_{h:H} C'.$$

这足以解释很多已有概念。

| 《文》的操作 | 数学内容 |
|---|---|
| 证 | 判断给定推导是否成立 |
| 懂 | 分析选定推导中的依赖与变境条件 |
| 说 | 搜索可用推导、代入与剩余义务 |
| 抽象 | 将已使用设定变成显式前提 |
| 辨认 | 为所需前提构造类型正确的代入 |

这些没有必要成为五类基础物。

需要保留 K L151 的限制。选定证明的充分前提不自动成为结论的最小必要前提。

---

## 5.3 事与流：有方向的可达经历

设：

$$S:\mathrm{Type},\qquad A:\mathrm{Type}$$

$$R:S\to A\to S\to\mathrm{Prop}.$$

$R(s,a,t)$ 表示在声明的过程模型里，从 $s$ 采取动作 $a$，允许到达 $t$。

有限经历由下列两条规则生成：

$$\mathrm{Trace}(s,[],s)$$

$$\frac{R(s,a,m)\quad\mathrm{Trace}(m,w,t)}{\mathrm{Trace}(s,a::w,t)}.$$

这正是 [`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L23-L37) L23–37 的结构。

经历的组合遵循该文件 [L73–75](../../../formal/Dao/Core/Kernel/Unfolding.lean#L73-L75) 的 `traceAppendIff`：

$$\mathrm{Trace}(s,u{++}v,t)
\iff
\exists m,\;
\mathrm{Trace}(s,u,m)\land
\mathrm{Trace}(m,v,t).$$

这比「两个动作各自可执行」多出一个实质要求。它们必须通过同一个可达中间状态接起来。

### 纯函数是其中一个特例

若有全函数

$$f:S\to A\to S,$$

可以令

$$R_f(s,a,t)\iff t=f(s,a).$$

K L145 的全步进机适合可执行、确定性、显式燃料的程序。

现实环境仍然可以包含非确定性、失败、外部输入和部分可用动作。普遍的过程语义应容纳这些情况。

把二者联系起来，需要说明何时程序实现了过程中的某种选择，何时它覆盖了全部可能。

### 动力学首先给出可达关系

定义：

$$s\preceq t
\iff
\exists w,\;\mathrm{Trace}(s,w,t).$$

见 [`Unfolding.lean` L379–382](../../../formal/Dao/Core/Kernel/Unfolding.lean#L379-L382) 的 `Reach`。

它是自反、传递的关系。

不可逆可以精确定义为：

$$\mathrm{Reach}(s,t)\land \neg\mathrm{Reach}(t,s).$$

这比「某个语句叫作 `cut`」更有内容，也比「进入吸收态」更加一般。

---

## 5.4 验：观察造成的等价关系与前缀拓扑

主体并不直接拥有全部状态。

设：

$$q:S\to Q$$

是一种观察方式。定义：

$$s\sim_q t\iff q(s)=q(t).$$

一个性质 $P:S\to\mathrm{Prop}$ 可以由这一观察精确读出，当且仅当：

$$\forall s,t,\quad q(s)=q(t)\Rightarrow(P(s)\leftrightarrow P(t)).$$

这是 [`formal/Dao/Core/Observation.lean` L331–338](../../../formal/Dao/Core/Kernel/Observation.lean#L331-L338) 的 `readsOffIffFibers`。

若存在：

$$q(s)=q(t),\qquad P(s),\qquad\neg P(t),$$

就得到 `FiberSplit q P`。见同文件 [L103–110](../../../formal/Dao/Core/Kernel/Observation.lean#L103-L110)。

这已经给出了「哪些区别被观察保留」的精确语言。

### 从当前观察走到完整历史

令 $\Omega$ 为轨迹空间，$D:\Omega\to\mathrm{Prop}$ 为容许轨迹类。

给定截至时间 $T$ 的记录：

$$\pi_T:\Omega\to Q_T.$$

所有与已见记录 $h$ 相容的可能经历为：

$$B_T(h)=\{x\in\Omega\mid D(x)\land\pi_T(x)=h\}.$$

如果前缀确实具有一致的截断映射，即较长前缀能恢复较短前缀，则这些集合构成容许轨迹空间上的一组基本开集。

这就是这里真正需要的前缀拓扑。

- 同一个基本开集中的轨迹暂时无法由这段记录分开。
- 增加观察可能使原集合进一步细分。
- 每个有限阶段都能找到相反延伸时，有限经历不能提供目标的一般判定。
- 对原过程施加额外容许条件，证书可能重新成为可能。

要注意，F 的一般定理允许任意 `prefixOf`，没有普遍要求时间之间的截断一致性。将它发展为上述拓扑需要补上这条结构条件。

### `FiniteLog` 已经给出了非常好的基础边界

F [L71–82](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L71-L82)、[106–147](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L106-L147)：

$$\begin{aligned}
&\mathrm{ExactPrefixCert}(\pi,D,P,T)\\
\iff{}&
\forall x,y\in D,\;
\pi_T(x)=\pi_T(y)
\Rightarrow(P(x)\leftrightarrow P(y)).
\end{aligned}$$

若 $P$ 在 $D$ 上满足双重否定稳定性，才进一步得到：

$$\mathrm{ExactPrefixCert}
\iff
\neg\mathrm{PrefixSplit}.$$

F [L149–162](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L149-L162) 的 `noSplitConverseIsClassical` 说明去掉稳定性会引入额外的逻辑力量。

另一个重要细节是 `ExactPrefixCert` 的解码器类型为 `Q → Prop`。这还不直接给出一段可执行、可判定而且能在期限内完成的算法。

因此需要分别记录：

1. 存在精确的命题性解码。
2. 有可计算的解码器。
3. 能在允许的代价与期限内完成。

蓝图尚未充分区分这三个保证。

---

## 5.5 覆盖与粘合：另一种必须保留的局部结构

空间上的重叠，与时间上的前缀，是两种不同关系。

[`formal/Dao/Core/CoproductAndCovering.lean` L557–576](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 已给出了非常具体的 `CoverSite`：

```lean
covers       : Patch → Point → Prop
chartOf      : Point → Patch
chartCovers  : ∀ x, covers (chartOf x) x
localValid   : Patch → (Point → Val) → Prop
localRespects : ...
```

每个片区有自己的有效性条件。

一个 `CompatCocone` 提供各个片区的有效截面，并要求它们在所有重叠处逐点相同。

[L614–616](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 的 `globalGlueIffCompatCocone` 说明：

$$\mathrm{GlobalGlue}(C)
\iff
\mathrm{Nonempty}(\mathrm{CompatCocone}(C)).$$

这里有三个应该分开的判断。

- 某组已经指定的局部读法是否相容。
- 是否存在某个全局有效解释。
- 全部可能的全局解释是否对当前任务给出相同答案。

固定一组相容截面后的逐点唯一性，由 [L604–609](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 的 `glueOfCompatCoconeUnique` 给出。它没有证明所有不同局部候选都导向唯一的全局解释。

所以 B L145 的 `Glued / Ambiguous / Incompatible / Unknown` 需要重新规定所判断的命题。尤其要允许「有多个合法解释，但它们对当前行动完全同答」。

这种情况下，语义歧义真实存在，行动却可能已经可以确定。

---

## 5.6 最重要的一步：保留当前答案，还要保留后续答案

这是现有蓝图最值得补入的数学支柱。

C [L26–40](../../../formal/Dao/Core/Kernel/Continuation.lean#L26-L40) 定义：

```lean
after step ask (word, question) s
Same step ask s t
```

就其内容而言：

$$s\equiv_{\mathrm{future}}t$$

当且仅当对任意有限操作序列 $w$ 和允许的问题 $c$，

$$\mathrm{ask}(c,f_w(s))
\leftrightarrow
\mathrm{ask}(c,f_w(t)).$$

C [L47–49](../../../formal/Dao/Core/Kernel/Continuation.lean#L47-L49) 的 `sameIffBestSound` 给出了同一关系的不变式刻画。

C [L77–79](../../../formal/Dao/Core/Kernel/Continuation.lean#L77-L79) 的 `exactSummaryIffSame` 则给出摘要保真的精确条件：

$$\mathrm{ExactSummary}(\mathrm{after},q)
\iff
\forall s,t,\;q(s)=q(t)\Rightarrow
\mathrm{Same}(s,t).$$

这可以直接用于审计封口、压缩、模块接口、IR 降落和跨主体解释。

### 一个击穿现有 `LossySeal` 规格的反例

取状态：

$$S=\mathrm{Bool}\times\mathrm{Bool}.$$

观察只看第一位：

$$q(x,y)=x.$$

声明保留谓词：

$$P(x,y)\iff x=\mathrm{true}.$$

取两个状态：

$$s=(0,0),\qquad t=(0,1).$$

它们当下观察相同，且对 $P$ 的答案相同。

现在允许一步：

$$\mathrm{swap}(x,y)=(y,x).$$

于是：

$$P(\mathrm{swap}(s))=\mathrm{false},$$

$$P(\mathrm{swap}(t))=\mathrm{true}.$$

B L148 的 `kept_preds` 如果只检查当前谓词对 `face` 的封闭性，就会允许这次封口。下一步却已经产生不同结果。

这个反例说明：

**可用于显示的摘要、可用于回答当前问题的摘要、可继续驱动计算的摘要，各自需要不同的保真条件。**

甚至 `Continuation.Same` 也还需要进一步区分。C L75–76 已明确提醒，若要直接在摘要上更新摘要本身，还需要摘要的纤维对每一步封闭。

即：

$$q(s)=q(t)\Rightarrow q(f(s,a))=q(f(t,a)).$$

这条条件成立后，才有根据构造只依赖摘要的确定性更新。

对非确定过程，应另外规定后继集合之间需要满足的模拟关系。现有 `Continuation.Same` 的定理直接处理的是确定性步进。

### 这也给出了《文》演化时应该怎样重新检查旧含义

C [L101–105](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105) 的 `extensionIff` 非常重要。

新增问题和操作后，旧的同答关系保持，当且仅当：

1. 新问题不能区分原来同答的对象。
2. 新操作把原来同答的对象继续送到原来同答的对象。

所以 `开维`、引进新操作、增加新读者、修改应用范围，都可能导致旧摘要不再充分。

这比单纯沿 `posit_cone` 或 `UseId` 传播失效更深一层。**依赖项可能一个没变，允许提出的问题却已经变了。**

---

## 5.7 从观察走向决定：还需要主体、选择与期限

[`formal/Dao/Core/Observation.lean` L802–824](../../../formal/Dao/Core/Kernel/Observation.lean#L802-L824) 的 `Response.Shared` 给出了一个非常关键的区别。

$$\exists f:Q\to A,\quad
\forall s,\;B(s)\Rightarrow ok(s,f(q(s))).$$

它要求主体凭手中可见的信息，使用同一条规则，在所有容许处境下作出可行选择。

这与

$$\forall s,\;\exists a,\;ok(s,a)$$

不同。

后者可能需要一个全知者替各个真实状态分别选择。

也不能把「两个解释给出了不同动作」直接等同于 `Response.conflict`。真正的冲突要求它们在同一观察下没有共同可行动作。

例如：

- 第一种处境允许 `{等待, 停止}`。
- 第二种处境允许 `{继续, 停止}`。

两边各自推荐不同动作，仍然存在统一可用的 `停止`。

所以蓝图 B L145 中的「两个合法粘合给出相反动作 → 缺」，需要明确所问究竟是动作推荐是否唯一，还是有无安全的共同行动。

### 关于期限

O L193 已经把一般性期限判据标为开放问题。蓝图 B L166–167 却立下输出期限与最粗探针的一般承诺。

一个足够诚实的期限分析，至少要给出：

- 当前还可能有哪些状态；
- 有哪些允许的干预；
- 探针耗费多少时间和资源；
- 等待这些时间后还剩哪些可达行动；
- 在这些行动中是否仍有统一可用的选择。

知道了一个正确答案，可能已经来不及使用它。

这正是 A L11、62–66 提出的核心问题。

---

## 5.8 契与责：规范参数必须独立给出

`PositTag::Yuan` 可以表示一个选定的立向，但还不足以表达完整的责任关系。

至少需要可以表示：

$$\mathrm{Authorized}(i,a,h)$$

$$\mathrm{Committed}(i,c,h)$$

$$\mathrm{Affected}(j,a,h)$$

$$\mathrm{CanRevoke}(i,c,h)$$

其中 $i,j$ 是主体，$h$ 是带时间的经历，$a$ 是动作，$c$ 是承诺内容。

这些关系的具体定义需要由应用领域提供。

[`formal/Dao/Core/Boundaries.lean` L222–228](../../../formal/Dao/Core/Kernel/Boundaries.lean#L222-L228) 的 `ParamIndep.entailsIffUniversal` 已经给出形式边界。若一条可满足的律独立于价值参数，则它能推出某个价值目标，当且仅当该目标对全部候选参数都成立。

这意味着：

- 测量结果不能自行产生授权。
- 授权不能自行产生物理可行性。
- 物理可行性不能自行决定该由谁承受代价。
- 某人曾经签署，也不能自行证明此刻仍具有同样权限。

B L208、213 的事后通告和签署协议值得保留，但「当时谁本可改变哪项决策」需要实际的权限、可见信息、可达行动与期限证据。单纯遍历依赖图只能确定谁与记录相关。

---

# 六、重新解释 `SerialStream.lean` 的地位

[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 是一份有价值的结构分离证明。它还不能单独承担完整语言本体或通用执行语义。

| 已有结果 | 精确支持的判断 | 尚未支持的推广 |
|---|---|---|
| `bareStreamExactIffKeyIndep`，S [L33–49](../../../formal/Dao/Core/Communication/SerialStream.lean#L33-L49) | 固定状态表示下，所有键和词上消去键的充要条件 | 任意语言必须采用固定四元组 |
| `ablationStep`，[L52–75](../../../formal/Dao/Core/Communication/SerialStream.lean#L52-L75) | 三个布尔分量各可影响特定构造的结果 | 三种因素在真实语义中普遍不可约 |
| `syncedIffJointReset`，[L93–107](../../../formal/Dao/Core/Communication/SerialStream.lean#L93-L107) | 两侧状态空间有起点时，全初态同步等价于共同读数重置 | 一切成功沟通都需要遗忘初态 |
| `Bridge`、`bridgeFoldl`，[L110–124](../../../formal/Dao/Core/Communication/SerialStream.lean#L110-L124) | 保持读数并逐步交换的映射保持有限执行 | 现实应用的模型关系已自动得到证明 |
| `surjectiveStreamNeverResets`，[L156–167](../../../formal/Dao/Core/Communication/SerialStream.lean#L156-L167) | 满射步进无法重置非恒定读数 | 所有可逆交流都无法传递理解 |
| `surfaceSyncAllowsDecisionConflict`，[L202–205](../../../formal/Dao/Core/Communication/SerialStream.lean#L202-L205) | 表面同步可以掩盖行动冲突 | 任意信息损失都会造成行动冲突 |
| `preCutProbeRestoresShared`，[L208–211](../../../formal/Dao/Core/Communication/SerialStream.lean#L208-L211) | 一个具体探针可恢复统一行动 | 任意冲突都存在及时、可行的探针 |
| `crossingSpansNotProperlyNested`，[L247–253](../../../formal/Dao/Core/Communication/SerialStream.lean#L247-L253) | 指定交叉区间不能按原区间直接严格嵌套 | 任意树表示、编码或编译都不可能表达它 |
| `pushPopRestoreExact`，[L331–343](../../../formal/Dao/Core/Communication/SerialStream.lean#L331-L343) | 有恢复截面时，指定试探能精确恢复 | 任意试探和任意嵌套都自动安全 |
| `exactSealIffNoFiberSplit`，[L383–386](../../../formal/Dao/Core/Communication/SerialStream.lean#L383-L386) | 对可判定谓词，封闭等价于无分裂 | 当前封闭自动保证全部未来行为 |
| `irrevCutEscapesRollback`，[L391–403](../../../formal/Dao/Core/Communication/SerialStream.lean#L391-L403) | 吸收态及恢复条件下，认识回滚不能恢复世界 | 一切 `Cut` 都是吸收态或已证明不可逆 |

还有一个很有启发性的细节。

S L52 的 `ablationStep` 是三个布尔量的 xor。虽然每个分量单独删除都会造成一个反例，但所有键对步进结果的影响实际上可以压缩为一个奇偶位：

$$k'=k_1\oplus k_2\oplus k_3.$$

因此现有反例同时告诉我们：

- 不能简单丢掉任意一个原始输入。
- 尚不能据此断言一定需要三个独立的语义维度。

寻找最小基础时，这个区别极为重要。

**某项信息有用，不等于它的现有表示方式具有不可约性。**

---

# 七、三种 Foundation 的严格比较

## Foundation I：CIC core + external shells

这是蓝图当前最接近的形态，但蓝图中也已经包含部分 Foundation III 的思想。

### 优势

- 可继续使用 K 中的极小演算。
- 与 Lean 具有清晰的形式对应方向。
- 可以通过普通归纳族和函数表达过程、轨迹、观察与回执。
- 受信代码相对容易控制。

### 根本风险

若 `WIR-1`、回执和行动协议各自拥有解释权，核只能验证收到的那条数学陈述。

系统可能同时拥有：

- 正确的数学模型；
- 正确的另一套执行逻辑；
- 正确签署的应用记录；
- 错误的三者对应关系。

这正是旧《文》已经经历过的失败模式。

### 什么结果会让我支持它

如果能在普通 CIC 库中完整实现下文要求的共同过程语义、观察语义、解释契约与执行保持，且所有外部系统只能构造和消费相应证据，那么完全可以继续使用这一实现形态。

届时它已经满足 Foundation III 的语义要求，无须为了名称另建一个核。

---

## Foundation II：Process/Site native core

以状态、动作、局部覆盖、观察与过程组合为原生基础。

### 优势

- 对执行、并发、观察、失效、回滚和信息损失具有直接的表达能力。
- `SerialStream` 的问题自然成为基础问题。
- 容易要求声明某句话在什么状态、什么观察条件下产生什么变化。

### 根本风险

「一切都是一次过程」很容易变成不可证伪的统一说法。

检查定理当然也是一个事件，但从

$$\mathrm{Trace}(\mathrm{checker},\mathrm{input},\mathrm{accept})$$

到

$$\Gamma\vdash p:C$$

仍需证明检查器的可靠性。

类似地，程序输出「同意」「安全」「已验证」，这些都是可以发生的事件。事件本身不保证输出内容为真。

若 Foundation II 为了解决这一点重新引入完整的判型、归纳、依赖推导和反射理论，它需要解释这套逻辑如何与 `KERNEL-0` 对应，如何避免重复维护。

### 什么结果会让我改选它

需要展示一个明确的过程基础，能够：

1. 定义并保持现有依赖类型判断与代入。
2. 给出充分的可靠性证明。
3. 保留已有 Lean 对应与计算规则。
4. 在不引入更多隐含假设的前提下，解决 Foundation III 无法表达的必要案例。

现有五份材料没有提供这类证据。

---

## Foundation III：Bi-primitive `理` + `事/验`，以 `Interpretation` 相接

### 优势

它允许明确表达三件事：

$$\text{什么成立}$$

$$\text{什么发生、什么被观察}$$

$$\text{前两者为什么在这里对应}$$

证明可以研究过程，过程可以承载证明检查。解释必须说明两者之间保留了哪些判断。

它也允许进一步表达：

- 同一条理的多个不同模型。
- 同一段经历的多个相容解释。
- 同一个观察摘要对应不同的未来。
- 同一事实基础上不同的价值选择。

这些区别无法通过增加一个统一的 `status` 字段得到。

### 根本风险

`Interpretation` 可能退化为另一种 `BridgePosit` 列表。

只要允许使用者自行填入「这两边对应」并把它作为无条件证据，Foundation III 就会重演 Foundation I 的断裂。

因此必须让它包含具体的、可检查的关系与证明义务。

### 综合比较

| 维度 | Foundation I | Foundation II | Foundation III |
|---|---|---|---|
| 数学证明表达 | 强 | 需另建或解释逻辑 | 强 |
| 动力学表达 | 可以表达，容易外置 | 直接 | 直接 |
| 现实观察与容许类 | 容易成为外围元数据 | 自然 | 一等语义 |
| 源陈述保真 | 需要独立约束 | 需要独立约束 | 由共同解释契约约束 |
| 执行保真 | 容易缺失 | 容易直接规定 | 必须给出实现对应 |
| 回执与结论对应 | 容易依赖约定 | 可能混淆事件与真值 | 区分观测事件与推导 |
| `SerialStream` 对应 | 可作库定义 | 自然 | 自然且能接回证明 |
| `KERNEL-0` 兼容 | 最直接 | 需重新论证 | 保留 |
| 主要失败模式 | 多套系统分别正确 | 将发生误当成立 | 解释契约空壳化 |
| 裁决 | 可保留其实现方式 | 目前不宜采用 | **推荐** |

---

# 八、Foundation III 的决定性内容：唯一的 `Interpretation`

以下是一份建议的数学规格轮廓，并非已经存在或已通过核验的代码。

## 8.1 对应至少要包含两端和关系

设形式模型为：

$$M=(S,A,R,q,\Phi),$$

其中 $\Phi$ 是声明要保持的性质族。

现实或执行侧的模型为：

$$W=(X,U,T,o,D).$$

其中：

- $X$ 是现场或实现状态；
- $U$ 是可实施动作；
- $T$ 是其转移关系；
- $o$ 是实际可获得的观察；
- $D$ 是本次声明覆盖的容许经历。

一个解释实例至少需要：

```text
Interpretation {
  formal_model
  target_model
  state_relation
  action_relation
  observation_relation
  claim_relation
  admitted_domain
  premise_mapping
  preservation_evidence
  remaining_obligations
}
```

`state_relation` 允许使用一般关系：

$$I:X\to S\to\mathrm{Prop}.$$

没有必要预设每个现实状态都能唯一、无损地翻译成形式状态。

## 8.2 应当强制的五类证明义务

### ① 前提对应

对原律的每一个必要类型参数和前提，要么给出符合类型的代入，要么保留明确的洞。

由解释引入的新经验假设另行进入语境。

不允许靠一个自由填写的 `Vec<BridgePosit>` 宣告完成。

### ② 步进保持

以将模型安全性搬到执行侧为例，需要一种如下方向的模拟：

$$I(x,s)\land T(x,u,x')\land J(u,a)
\Rightarrow
\exists s',\;R(s,a,s')\land I(x',s').$$

其中 $J$ 是动作对应，并须另外保证所考虑的实际动作都得到覆盖。

若要声称形式模型中的每个计划都能由现实实现，还需要相反方向的可实现性依据。

这两个方向不能互相冒领。

S [L110–124](../../../formal/Dao/Core/Communication/SerialStream.lean#L110-L124) 的 `Bridge`、`bridgeFoldl` 是对应确定性情形的良好起点。

### ③ 观察保持

需要证明或明确假设，模型拿来做决定的读数确实可以从现场当时可得的记录中获得。

例如：

$$I(x,s)\Rightarrow q(s)=d(o(x)).$$

在有噪声、区间测量与缺失数据时，可以将等式放宽为显式的兼容关系。

不能使用现场主体当时尚不可见的信息替它选择动作。

### ④ 结论搬运

若原定理的结论为 $P(s)$，目标主张为 $Q(x)$，至少应有：

$$I(x,s)\land P(s)\Rightarrow Q(x).$$

若声称两边完全等价，就需要双向证据。

这一条会直接阻止蓝图雪蟹案例中从一般 `BayTraj` 条件跳到特殊 `FisheryParams` 可持续性结论。

### ⑤ 历史、范围与后续保持

解释必须说明：

- 覆盖哪些对象、时间和经历；
- 时间单位和测量口径如何对应；
- 允许哪些后续操作与问题；
- 摘要是否保留了这些操作之后的答案；
- 解释在什么情况下失效。

这使 `FiniteLog` 与 `Continuation` 成为同一契约中的两个互补部分。

前者约束过去的记录能支持什么。后者约束保留下来的信息能否继续支持未来的问题。

---

## 8.3 `ApplicationRecord` 应当成为解释实例的投影

我建议将蓝图中的依赖关系改成：

```text
受控原文
    │
    ▼
经检查的陈述、过程、观察与问题
    │
    ├── Check ──► 证明及其精确依赖
    │
    └── Interpretation
              │
              ├── 类型正确的代入
              ├── 过程与观察对应
              ├── 结论搬运
              └── 尚欠义务
                      │
                      ▼
                 有范围的应用
                      │
         ┌────────────┴────────────┐
         ▼                         ▼
     证据与回执                 授权与承诺
         │                         │
         └────────────┬────────────┘
                      ▼
               实际行动与新观察
                      │
                      ▼
             重算适用性与剩余选择
```

其中 JSON 可以继续使用。

但 JSON 的职责是序列化、持久化和交换，不应成为第二个独立决定命题含义的地方。

`ApplicationRecord` 应由解释实例、所选证明根与证据快照生成。

`ReceiptLedger` 应记录外部事件及其证据材料，并通过同一个解释关系确定它们究竟支持或反驳哪项义务。

---

# 九、四值、回执与行动状态需要再分一次

蓝图 B L74、87 正确撤回了「所有回执失败都变缺」。

但 B L157–160、198–204 仍混合了不同对象上的判断。

建议将以下四个维度分别保存。

| 维度 | 可能的结果 |
|---|---|
| 形式判断 | `定 / 悖 / 缺 / 未`，带相应见证与目标 |
| 证据状态 | `Valid / Stale / Refuted / Straddles / Conflicted / Unrun` |
| 应用状态 | 条件成立、待补义务、暂停、撤回、历史退场 |
| 行动状态 | `Prepared / Authorized / Submitted / Confirmed / Failed / Indeterminate` |

尤其要避免以下错误：

- `Refuted` 自动产生核内的 `C → Empty`。
- `[8,12]` 横跨阈值 `10`，就自动得到两个都满足其余约束的分裂模型。
- 某一份证明的依据过期，便撤销具有其他有效证明根的同一结论。
- `Submitted` 被解释成物理效果已确认。
- 一个形式上的 `Trace` 被解释成现实行动已经发生。

四值本身也需要作用在明确的问题上。

同一时刻可以同时成立：

- `定`，已经证明两个可能世界在观察上不可区分。
- `缺`，无法依据该观察判定某个目标。
- `悖`，某个宣称能够精确判定的算法被反例驳倒。
- `未`，尚不知道哪种新探针可以及时解决问题。

这四句并不矛盾。

若只给整个应用一个四值，就会丢掉这种结构。

---

# 十、必须怎样修改 `NATIVE-WEN-BLUEPRINT.zh.md`

按重要性排序，我建议作以下实质修改。

| 优先级 | 蓝图位置 | 修改 |
|---|---|---|
| P0 | §1.1，[L21–50](NATIVE-WEN-BLUEPRINT.zh.md#L21-L50) | 将四层降为工程视图。新增双原始语义基础以及理、事、验、契四种判断责任 |
| P0 | §1.2，[L54–55](NATIVE-WEN-BLUEPRINT.zh.md#L54-L55) | 收窄双核与 Lean 的保证范围，分别说明判型正确、源保真、模型对应及世界适用 |
| P0 | §3.2，[L129–149](NATIVE-WEN-BLUEPRINT.zh.md#L129-L149) | 在 `WIR-1` 前定义唯一的 `Process / Trace / Observation / Admitted` 语义，要求 IR 对其给出解释 |
| P0 | §3.3，[L175–191](NATIVE-WEN-BLUEPRINT.zh.md#L175-L191) | 将 `ApplicationRecord` 改成有类型的 `Interpretation` 实例投影，补齐原律代入与结论搬运 |
| P0 | §4，[L243–323](NATIVE-WEN-BLUEPRINT.zh.md#L243-L323) | 撤回两个案例已证明零断层的表述，将传感器与雪蟹案例改成首批反例 |
| P0 | §5.3，[L402–425](NATIVE-WEN-BLUEPRINT.zh.md#L402-L425) | 把实际执行与形式过程的对应纳入验收，恢复 C09 类反例的地位 |
| P1 | §3.2，[L145–149](NATIVE-WEN-BLUEPRINT.zh.md#L145-L149) | 区分指定截面相容、全局解释存在、任务同答和行动兼容 |
| P1 | §3.2，[L148](NATIVE-WEN-BLUEPRINT.zh.md#L148) | 引入 `Continuation.Same` 与摘要更新封闭性，覆盖后续行为 |
| P1 | §3.2，[L152](NATIVE-WEN-BLUEPRINT.zh.md#L152)、[414](NATIVE-WEN-BLUEPRINT.zh.md#L414) | 将一律要求 `FaceId` 改变，修订为相应语义身份与可观察行为的保持检查 |
| P1 | §3.2，[L166–167](NATIVE-WEN-BLUEPRINT.zh.md#L166-L167) | 最粗探针与期限必须附定义域、可计算性、时机和存在性依据 |
| P1 | §3.3，[L194–213](NATIVE-WEN-BLUEPRINT.zh.md#L194-L213) | 分离形式判断、证据状态、应用状态和动作状态 |
| P1 | §3.3，[L206–224](NATIVE-WEN-BLUEPRINT.zh.md#L206-L224) | 对责任、授权、撤回、迟到失效与 `开维` 增加可达性和后续问题重检 |

现有的极小内核、独立检查器、规范字节、精确依赖集合、有限求解、明确拒绝静默丢弃等机制都可以保留。

需要改变的是它们共同服务的语义规格。

---

# 十一、怎样判断 Foundation III 仍然选错了

按照 A L37–50 的研究原则，不能把这次设计选择变成新的不可证伪信条。

我建议只做以下七个有界判别。三种基础必须面对同一组案例。

| 判别 | 必须得到的结果 | 它检验什么 |
|---|---|---|
| 原句改写 | 删除 `器守不竭` 的留存步进，在实际依赖处失败或留下对应义务 | 陈述保真 |
| C09 | 同一输入在源语义、核内求值、执行迹和宿主中一致 | 执行保真 |
| 传感器冲突 | 指定重叠相等被驳倒，独立纯律继续有效 | 局部相容与依赖范围 |
| `swap` 反例 | 当前答案可保留，继续执行所需的摘要被拒绝 | 后续行为保真 |
| 两海湾 | 同首季记录、相反长期命运，在容许类中产生 `PrefixSplit` | 观察与现实适用边界 |
| 雪蟹 | 缺失繁殖门槛及模型对应时，即使回执全绿也不能推出长期结论 | 解释完整性 |
| 已提交动作后撤回 | 撤销未来依据，保留过去事件，区分实际可撤回权限和迟到通知 | 承诺与不可逆性 |

其中两海湾的反例已经有直接的 Lean 基础。[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) [L182–189](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L182-L189)、[201–211](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L201-L211) 的 `twoBaySeasonOneSplit` 与 `singleSeasonLogSplitsMultiSeasonFate` 明确要求容许类包含两条轨迹。

这恰好可以检验一个系统有没有偷偷替现实排除不利的可能性。

### 具体的改判条件

**若 Foundation I** 可以仅靠现有 CIC、普通库定义和一个共同的解释关系完成全部判别，并且没有第二份独立语义，那么无需引入任何新的受信基础。

**若 Foundation II** 可以独立给出同样强的推导可靠性、Lean 对应与执行保真，同时显著减少重复的语义定义，应重新考虑采用它。

**若 Foundation III** 仍需手工为每一个案例另写一份解释器、私有回执规则或特殊目标翻译，那么它已经失败。此时应收缩解释契约，重新寻找真正共用的关系。

不要在这些判别尚未通过时，以更多语料、更多 crate 或更多测试绿灯替代答案。

---

# 十二、最后的判断

早期《文》的问题，确实不能仅解释为代码债务。

两份现役台账仍保留着具体证据：

- [`wen/spec/statement_fidelity_ledger.json` L2371–2380](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2380) 记录了 84 条核对原句、172 条尚未形式化，其中 148 条骨架、24 条模板。
- [`wen/spec/exec_noop_ledger.json` L4–15](../../../wen/spec/exec_noop_ledger.json#L4-L15) 记录了 4,038 个混合统计单位中的 368 个丢弃子句和 482 次 fallback。该文件自己也说明了分母和 fallback 的统计限制。

这些现象背后有一个共同原因。

**系统允许不同部件各自决定一句话是什么意思，然后用局部正确性证明整体正确。**

本次蓝图已经大幅改善了局部正确性。然而，它仍没有充分规定，从原句到形式陈述，从形式陈述到可运行过程，从过程到主体所知，从主体所知到现实应用，再到授权行动，究竟有哪些区别必须一路保留下来。

我认为《文》最值得统一的内容，正是这条要求：

> 一句话在被解释、执行、压缩、传递和重新应用之后，仍然能够交代它说了什么，依赖什么，对哪些经历成立，谁在当时能够知道什么，以及谁还能够改变什么。凡有区别在途中失去，都能指出失去的位置、影响的判断和现有的补救条件。

`KERNEL-0` 给出推导的依据。

`Process / Trace` 给出事情接续的依据。

`CoverSite / FiniteLog / Continuation` 给出局部如何合成、过去留下什么和未来还能分辨什么的依据。

`Interpretation` 负责证明这些依据在具体应用中确实接得起来。

`契 / 责` 保留行动者的选择与承担，也给后来者留下重新审视的可能。

**这才是我建议采用 Foundation III 的理由。它允许《文》保持一个共同的语义体系，同时诚实地保留证明、发生、知情与承担之间无法互相替代的区别。**

---

**审阅范围说明**

全程只读，未修改任何文件，未读取 `docs/design/nature-of-wen/` 中任何 `11-*` 至 `15-*` 的同级文件。完成了指定五份原文、相关 Lean 定义与证明陈述、桥接文件及两份规格台账的静态核对。文中的新增反例为定义层面的手算推演，尚未形式化验证。遵照只读审阅要求，未运行编译、测试或门禁，全量检验留待阶段末。

---

## 第二部分 · 仓库引用与算例的直接核验记录（Verification Notes）

以下各项均在 Codex Astra 运行结束后，于当前工作区（`HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`）通过直接读取原文与手算独立复核：

| 核验项 | Astra 所引位置与内容 | 直接复核结果 |
|---|---|---|
| **蓝图基线与结构** | [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md#L5) L5 基线、`3+1` 分层（L21–50、L84）、三把钥匙范围（L54 vs L120–123）、`ApplicationRecord`（L175–191）与 `ReceiptLedger`（L194–213） | **核实无误**。L5 确为 `cda2dfaf...`，与 `HEAD = 980210ef...` 不同；L54 称「三把钥匙直读同一份自足规范字节」，而 L120–123 实际为 Key 1/Key 2 直读 `&[u8]`、Key 3 导出至 `Kernel0Corpus.lean`。 |
| **核心文档引用** | [`AGENTS.md`](../../../AGENTS.md#L11-L70)、[`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md#L15-L30)（含 L107–113、L143–149、L159–164、L180–190、L202–208、L240）、[`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md#L28-L42)（含 L78–88、L193、L210） | **核实无误**。引文（如 K L208「两者长在同一台机上，但不是同一个算子的两个实例」、O L86 C09 `(10,2)` 运行得 `4` 核内得 `10`）与行号、语境一致。 |
| **Lean 定理与符号** | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)（L33–49, 52–75, 93–107, 110–124, 156–167, 202–211, 247–253, 331–351, 383–386, 391–403）、[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean)（L23–37, 73–75, 379–382）、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean)（L103–110, 331–338, 802–824）、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)（L71–82, 106–162）、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（L557–576, 604–616）、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean)（L26–49, 75–79, 101–105）、[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)（L222–228）、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)（L99–110, 182–211, 230–249, 380–384, 429–447） | **核实无误**。全部符号拼写、类型签名与行号区间均与当前仓库文件逐行吻合；`ablationStep`（`SerialStream.lean` L52–53）确为 `Bool.xor k.1 (Bool.xor k.2.1 (Bool.xor k.2.2 s))`。 |
| **案例一 · 传感器反例与类型错配** | [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md#L259-L274) `North`/`South` 截面与 `ScopedState (Prod Bool Bool) Bool` + `save id` + `pushPopRollbackExact` | **核实无误**。在重叠位置 `i=1` 处 `North=false, South=true`，在 `i=2` 处 `North=true, South=false`，直接违反 [`CoproductAndCovering.lean` L575–576](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) `CompatCocone.overlapAgree`；`pushPopRollbackExact`（[`SerialStream.lean` L347–351](../../../formal/Dao/Core/Communication/SerialStream.lean#L347-L351)）要求 `ScopedState S S`，故 `S = Bool × Bool` 与 `F = Bool` 类型不匹配，且 4 态无法单射进 2 态帧以满足 `pushPopRestoreExact`（L331–343）。 |
| **案例二 · `BayTraj` vs `FisheryParams` 与算术** | [`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md#L299-L314) 与 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L380-L384) | **核实无误**。`multiSeasonSustainabilityIff`（L380–384）确为 `p.broodMin + p.harvest ≤ p.initStock ∧ p.harvest ≤ p.regenGain`。代入反例 `(initStock=6, regenCap=10, broodMin=5, harvest=2, regenGain=2, floor=5)`：`harvest ≤ regenGain` 成立且满足正性与初始范围假设，但 `6 - 2 = 4 < broodMin = 5`，故 `stockAt p 1 = 4 < floor = 5`。算术比值 `1400 / 123.85 ≈ 11.304` 与 `1276.15 / 123.85 ≈ 10.304` 差值确为 `1.000`。 |
| **`LossySeal` `swap` 反例** | 审阅报告 §5.6 | **手算核实无误**。`s=(0,0)` 与 `t=(0,1)` 在 `q(x,y)=x` 与当前谓词 `P(x,y) ↔ x=true` 下同值，经 `swap(x,y)=(y,x)` 后 `P(swap(s))=false` 而 `P(swap(t))=true`，击穿仅查当前谓词封闭的 `kept_preds`（[`NATIVE-WEN-BLUEPRINT.zh.md` L148](NATIVE-WEN-BLUEPRINT.zh.md#L148)），印证 [`Continuation.lean` L75–79](../../../formal/Dao/Core/Kernel/Continuation.lean#L75-L79) 对后续同答与纤维封闭的区分。 |
| **保真与静默丢弃台账** | [`wen/spec/statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2380)、[`wen/spec/exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json#L4-L15) | **核实无误**。`overall` 确记 `checks_the_written_sentence: 84`、`not_yet_formalised: 172`（`skeleton: 148`、`template: 24`）；`totals` 确记 `clauses: 4038`、`dropped_clauses: 368`、`fallback_reads: 482`，且 L4 `meaning` 明确标注混合统计单位与流不敏感下界限制。 |

*检查口径说明：本核验为静态源码/文档比对与手工算例复核；依只读审阅分工，未运行 Lean/Cargo 编译、测试或全量门禁，全量检验留待阶段末统一执行。*
