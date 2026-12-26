# Blueprint v2 独立架构审阅（Codex Astra Independent Review）

> **日期：** 2026-12-17  
> **角色与范围：** Cycle-A 独立只读架构审阅（严格隔离：未读取 `17a-v2-cut-and-phi-audit.zh.md` 与 `17b-v2-dynamics-completeness.zh.md`；仅写入本文件，未新建 `.lean` 文件，未修改任何代码或其他文档，未执行 `git add` / `git commit`）。  
> **调用命令：** `cd /Users/ren/theories && cx -m astra -e high --fresh`（通过标准输入传入只读审阅指令，`WaitMsBeforeAsync: 10000`, `NotificationTimeoutSeconds: 300`）  
> **实际模型与推理档位：** `gpt-6.3-astra` / `high`（`sandbox_mode="read-only"`）  
> **Session ID：** `01a28326-ab69-7223-8397-058fd1228757`  
> **耗时与用量：** `448s`（`7m28s`），`1946.0k tokens`，`24 cmds`  
> **工作区基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`

---

## 第一部分 · Codex Astra 原文完整审阅报告

# Blueprint v2 独立架构审计

**裁决：保留 Foundation III 作为研究方向，撤回其作为「终局底座」的裁决。当前规格不足以支撑受信实现。**

v2 最重要的进步，是把形式推导、世界过程、观察证据和规范授权分开，并要求解释关系承担跨界证明义务。最严重的问题也出在这里——**它规定了跨界时必须保持什么，却没有规定谁有资格确认这些保持关系成立，以及确认本身凭什么可信。**

此外，现有 Lean 库已经包含比 v2 所选基础更强的过程、观察及交接结构。V3 应先接回这些成果，再判断是否值得自研新核。

---

## 一、审计范围与证据标准

以下采用文件简称，所有行号均来自本次直接读取。

| 简称 | 文件 |
|---|---|
| `V2` | `docs/design/nature-of-wen/16-unified-picture-and-blueprint-v2.zh.md` |
| `D12` | `docs/design/nature-of-wen/12-complete-topo-dynamics.zh.md` |
| `D13` | `docs/design/nature-of-wen/13-fundamental-categories.zh.md` |
| `D14` | `docs/design/nature-of-wen/14-foundation-tension-audit.zh.md` |
| `D15` | `docs/design/nature-of-wen/15-deep-review-astra.zh.md` |
| `V1` | `docs/design/nature-of-wen/NATIVE-WEN-BLUEPRINT.zh.md` |

文中区分三类证据。

- **源码已有**：直接核对过的 Lean 定义、定理陈述与证明前提。
- **审计反例**：根据所读定义自行构造的反例，未新增 Lean 文件或运行形式验证。
- **V3 建议**：建议新增的规格与验收条件，不冒充现有定理。

### 风险总表

| 编号 | 等级 | 缺陷 | 直接依据 |
|---|---|---|---|
| A1 | P0 | 删除 `Posit` 后，外部实例身份与依赖传播缺少替代规格 | `V2:114–123,158` |
| A2 | P0 | 测量反作用未进入统一观察语义 | `V2:115–116`、`D12:20–21,143–150` |
| A3 | P0 | `lossyFaceSeal` 的实际恢复操作可以破坏已通过的摘要保证 | `V2:64–65` |
| A4 | P1 | 有限串行同步被推广为活对话基础 | `V2:53–54,70–71,130` |
| B1 | P0 | `Φ` 五项义务没有完整的检查者、非空性与信任边界 | `V2:86–95,118,122,142` |
| C1 | P0 | 非确定过程被确定性摘要判据覆盖，缺少策略保证 | `V2:65,69,142` |
| C2 | P0 | 异步提交、迟到回执和撤销之间没有一致性协议 | `V2:115,121–123,154` |
| C3 | P0 | 演化没有在途迁移语义 | `V2:72–76` |
| C4 | P0 | `M4` 具备权限谓词，缺少可执行的争议与修订过程 | `V2:117,154,183` |

这里的 P0 表示存在规格允许、足以破坏相应保证的执行或解释，不表示已经在生产实现中复现漏洞。

---

# 二、`M1/M2/M3/M4` 切分审计

## 2.1 删除 `Posit` 可以成立，删除它承担的责任则不成立

`V2:114,130,142,158` 与 `D14:112–115,148–153` 主张把全部形式前提抽象进 `Δ_formal`，由 `Φ` 负责现实绑定。

纯逻辑层面，这个方向合理。把开放假定抽象为 `Π` 参数，可以消除证明体偷偷引用未公开设定的路径。

但原来的 `Posit` 至少承担了四项不同的责任。

| 原有责任 | 删除后的风险 |
|---|---|
| 类型化开放前提 | `Δ_formal` 能承担 |
| 区分同类型的不同现实实例 | 尚无明确替代身份规则 |
| 记录精确传递依赖 | 尚无等价于 `inferred_cone == declared_cone` 的新规则 |
| 标记经验、规范、来源与执行效应 | 分散至 `Φ`、`M3`、`M4`，缺少统一传播规则 |

依据为 `V1:109–120`、`D12:71–77`、`D13:123–127`。

### 反例 A1：两个 `Nat`，两次测量，一个错误的撤销范围

设两个独立观测都得到 `6`。

```text
北湾 2018 年存量 = 6
南湾 2018 年存量 = 6
```

在纯逻辑中，两个值相等当然没有问题。但它们不能因此共享观测身份、校准协议、有效期和撤销事件。

`V1:111` 明确让 `posit_id` 区分同类型实例。`V1:117–119` 还要求沿选定证明根追踪精确设定集合。`V2:121` 保留了 `UseDecl` 和证据快照，却没有给出取代这些机制的绑定身份与依赖闭包规则。

如果 `Φ` 只按字段类型与值绑定，北湾的校准失效可能错误污染南湾，也可能因值未变化而完全漏传。

更深的问题是，同一个 `FaceId` 可以实例化到无数不同的现实对象。即使纯证明没有隐藏依赖，也不能推出各实例拥有相同的经验依赖。

**裁决：** `D14:114,133` 和 `V2:142` 所称「源头消解 P0-1」只在封闭形式依赖这一狭义范围成立。现实依赖污染尚待解决。

### 反例 A2：透明字段展开既可能漏报，也可能过度拒绝

`D14:99–101,120–121,153` 要求机械展开透明结构字段，100% 覆盖开放前提和载体约束。

直接检查 `formal/Dao/Alignment/MultiSeasonRegen.lean:105–116`：

- `BayTraj` 有 `stock`、`harvest`、`regen`、`harvestLe`、`balance`。
- `bayStockConservation` 的证明只使用 `b.harvestLe k`。

如果一律要求取得 `regen` 与跨季 `balance` 的现实证据，连只涉及当季捕获与库存守恒的结论也可能被拒绝。反过来，若只查证明体实际引用的字段，又可能遗漏将现场对象认作完整 `BayTraj` 所必须承担的建模条件。

而 `formal/Dao/Alignment/MultiSeasonRegen.lean:429–446` 的 `toBayTraj` 给出的方向是特定 `FisheryParams` 到一般 `BayTraj`。它没有给出反向转换。

**V3 必须区分三件事。**

1. 形式证明实际依赖了什么。
2. 构造完整模型实例需要什么。
3. 当前现实目标究竟需要模型中的哪部分结构。

第三项若可以削弱，应另给弱化定理或局部解释，不能靠删除回执槽位实现。

### 反例 A3：墙被删掉后，已有语义仍在调用墙

`D12:77` 仍以 `WallTaint.join` 作为前提收缩的组成部分。

`formal/Dao/Core/CoproductAndCovering.lean:667–686,792–800` 明确区分 `hasS2`、`hasS3`、`hasU`、`hasEff`，并证明含执行效应的合并结果不能成为 `pureS1`。

`V2:158` 删除核内 `Wall`，但没有说明这项传播纪律的新归属。尤其 `hasEff` 不属于单纯的现实证据极性或规范授权。

**建议保留核外、可检查的类型化依赖图。** `M1` 不存现实设定，`Φ` 维护独立的 `BindingId`、来源、作用域、效应、反向依赖和失效传播。`M4` 管理规范来源及授权。每次实例化都应核对依赖集合，不能接受自行声明的「已覆盖」。

---

## 2.2 `M2/M3` 的分界无法容纳有扰动的测量

`V2:115–116` 把转移归 `M2`，把 `obs : S → Q` 归 `M3`。`D12:20–21,143–150` 又把认识操作定义为保持世界坐标不动。

这只完整描述了**已有记录的纯读取**。

### 已有定理的真实边界

`formal/Dao/Core/SerialStream.lean:306–310`：

```lean
(st.1, evalChartOp stepEpi st.2 op)
```

`modalChartStep` 保持世界坐标，因为定义直接复制了 `st.1`。

`formal/Dao/Core/SerialStream.lean:207–211` 的 `preCutProbeRestoresShared` 只是将读出从第一坐标换成两坐标，证明以 `Prod.snd` 选动作即可。没有采样转移、采样损耗或探针结果对环境的影响。

仓内甚至已有直接反例。

`formal/Dao/Analysis/QuantumExactSlice.lean:312–331`：

- `nonCommutingLudersDisturbs` 证明指定测量改变 `plusState`。
- `commutingLudersPreservesDiag` 证明同一测量保持指定对角状态。

因此，测量是否扰动状态取决于测量与状态之间的关系，无法由统一的只读观察类型预先决定。

### 反例 A4：为了知道还剩几尾鱼，取样杀死最后一尾亲鱼

设存量为 `5`，繁殖底线为 `5`。取样准确回报取样前存量，同时消耗一尾。

```text
取样前     stock = 5
报告       observed = 5
取样后     stock = 4
```

如果 `M3` 仅精化观察纤维，系统会获得正确的数字，同时失去维持繁殖的条件。精确读数与行动安全在这里发生反向变化。

`formal/Dao/Alignment/TimelyObservation.lean:88–120` 的 `ProbeSpec` 已考虑 `probeSafe`、延迟、成本及行动资源，但 `TimelyOK` 仍在原状态 `s` 上评价 `OK s a`。扰动影响可以由使用者预先编码，却没有通用的测后状态接口。

### V3 可以直接复用的基础

`formal/Dao/Core/Handoff.lean:19–40` 已经定义：

```lean
structure Channel (S D A O : Type u) where
  move : D → Process S A
  report : D → S → A → S → O
```

`after` 通过真实发生的转移和报告共同构造后继可能集合。

`formal/Dao/Alignment/ShengshengSkeleton.lean:85–87,529–549` 的 `ObsChannel`、`ObsNext`、`obsPreserves` 也已经表达了同一结构。

**V3 应将真实测量归入 `M2`，将测量所产生的记录、后验可能集和证据效力归入 `M3`。**

允许纯观察作为特例，但需要证明它对所声明的世界性质无扰动。可撤销认识、可补偿物理操作、不可逆物理操作也应分别判断。

---

## 2.3 `lossyFaceSeal` 还有一个比 `swap` 更直接的漏洞

这是本次审计中最值得立即补入判别集的新反例。

`V2:64–65,152,180` 已正确要求：

- 当前谓词封闭。
- `Continuation.Same`。
- 摘要更新对纤维封闭。

但是实际封口操作还有一个参数没有受到这些条件约束。

`formal/Dao/Core/SerialStream.lean:301–304`：

```lean
def lossyFaceSeal (face : S → Q) (embed : Q → S) :
    F → S → S :=
  fun _ inner => embed (face inner)
```

### 反例 A5：所有摘要检查通过，退栈后答案立刻翻转

取：

```text
S          = Bool × Bool
face(x,y)  = x
step(s,a)  = s
P(x,y)     = (x = true)
embed(b)   = (!b, false)
```

此时：

- 同一 `face` 的状态对 `P` 同答。
- 任意有限后续仍同答。
- `face` 对更新封闭。
- `embed` 甚至是单射。

然而：

```text
inner = (true, true)
seal(inner) = (false, false)
```

原命题从真变假。

`formal/Dao/Core/Continuation.lean:26–40,75–79` 约束的是摘要纤维。`formal/Dao/Core/SerialStream.lean:383–386` 约束的是可判定谓词的封闭性。两者均不约束实际的 `embed`。

必须补充至少以下条件：

```text
∀ z ∈ range(face), face(embed(z)) = z
```

如果退栈改变了后续操作或问题语言，还必须直接证明：

```text
∀ s, Same step ask s (embed (face s))
```

跨类型、跨语境的退栈则需要相应的关系模拟。

**这是 `V2:D4` 当前无法捕获的独立失效。**

---

## 2.4 活的 1D 串行交流仍然落在模块缝隙中

`V2:53–54,70–71,130` 以键控步进、同步、隐藏冲突和探针说明串行交流。

这些定理支持若干重要的分离结论，尚未给出活对话的语义。

| Lean 符号 | 真实保证 | 尚缺的能力 |
|---|---|---|
| `runUnder`、`bareStreamExactIffKeyIndep` | 固定键下对有限词列进行折叠 | 键如何随交流更新 |
| `Synced`、`syncedIffJointReset` | 所有初态读完相同词列后读数一致 | 根据对方回应选择下一句话 |
| `Bridge`、`bridgeFoldl` | 既有等变映射保持有限执行 | 双方如何发现或修正对应关系 |
| `surfaceSyncAllowsDecisionConflict` | 表面一致仍可能行动冲突 | 如何提出异议、澄清和更正 |
| `Run`、`runsRelated` | 给定运行及保持条件后证明运行相关 | 谁产生动作、何时获得发言机会 |

依据为 `formal/Dao/Core/SerialStream.lean:26–49,81–124,195–211`、`formal/Dao/Core/Unfolding.lean:340–376`。

### 反例 A6：完全可逆的交流也能实现实际同步

设发送者持有比特 `x`，接收者持有比特 `y`。发送者知道当前 `y` 时发送 `w = x xor y`，接收者执行 `y' = y xor w`。

对每个固定 `w`，更新都是双射。但实际交互后 `y' = x`。

这与 `surjectiveStreamNeverSyncs` 不矛盾。该定理排除的是一个预先固定的词列对所有初态产生共同重置，且要求读出非常值。见 `formal/Dao/Core/SerialStream.lean:155–180`。

它没有排除依赖历史的自适应通信。

此外，`V2:71` 所说「非单射商压缩」也不是定理直接推出的必要条件。例如自然数上的 `s ↦ 2*s` 是单射、非满射，却能把奇偶读出全部重置为偶数。

### 真正缺失的接口

考虑一句交流：

```text
甲：按昨天的数据执行。
乙：昨天的数据已撤回。
甲：停止，改用今天的。
```

乙的发言会改变甲接下来发出的符号、当前承诺的有效性、可采取的动作和剩余期限。

`D13:154–160` 将 `Speak` 主要表述为识别、实例化和产生带洞项。`D12:249,252` 也承认在线重断句与候选调度仍开放。

V3 应把对话作为跨模块运行协议明确安置。

- `M1` 描述消息内容、协议性质与可验证承诺。
- `M2` 承担发送、接收、轮次、打断、超时及更正事件。
- `M3` 维护各主体实际可见的历史、解释集合与分歧。
- `M4` 规定发言权、质疑权、撤回权和阻止行动的权限。

`Synced` 应保留为固定广播词的特殊定理。对话成功还需分别定义任务理解、可共同决策和可持续纠错。

---

# 三、`Φ` 验证悖论

## 3.1 五项义务目前由谁核验？

**严格答案：v2 没有交代完整。**

`V2:86–95,118,142` 宣布强制五项保持。`V2:122` 列出的受信部分包括双核、独立逆投影和强校验适配器。`V2:151` 又正确限定了三把钥匙的保证范围。

但这些部分之间缺少一份可复核的检查职责分配。

尤其 `D15:1091–1094` 明说其 `Interpretation` 是数学规格轮廓，尚未成为已核验代码。

| 义务 | 所需检查 | 现有证据的边界 |
|---|---|---|
| ① 前提代入 | 代入项良型、全部需要的绑定被覆盖 | `D15:1140–1146` 仅规定要求 |
| ② 步进模拟 | 初态相关、实际动作覆盖、每个后继均能模拟 | `D15:1148–1162` 给出方向，未给完整准入条件 |
| ③ 观察保持 | 现场主体当时能够取得并计算该观察 | `D15:1164–1174` 允许显式假设 |
| ④ 结论搬运 | 模型命题确实蕴含现场目标 | `D15:1176–1184` 给出逻辑形式 |
| ⑤ 历史与后续 | 覆盖域、版本、期限及后续语言满足要求 | `D15:1186–1198` 给出审计清单 |

### 核心矛盾

`D14:104–107,129–130` 要求 `事/验` 引擎保持有限、可判定、无依值类型与 NbE。

然而：

- `formal/Dao/Core/Unfolding.lean:23–37` 允许任意 `Prop` 转移关系。
- `formal/Dao/Core/Continuation.lean:26–32,101–105` 对任意有限操作词及所有相关状态量化。
- `formal/Dao/Alignment/MultiSeasonRegen.lean:105–110,129–130` 包含对所有自然数季节量化的条件。

有限确定性运行引擎不能仅凭字段遍历和有限回执就普遍裁定这些命题。

如果把全部证明义务交回一个能解释任意过程、世界绑定与证明语言的统一验证器，Foundation III 的受信基础会重新集中。如果交给未经证明的脚本，系统又回到了 `V2:28–29` 已经批判的绕过路径。

**v2 尚未构成一个逻辑上必然无解的悖论，但它确实留下了没有终止点的信任追问。**

---

## 3.2 五项义务可以在错误解释下全部成立

### 反例 B1：空关系

`D15:1132–1136` 允许一般状态关系 `I : X → S → Prop`。

令：

```text
I(x,s) := False
```

则 `D15:1152–1156,1170,1180` 中的步进模拟、观察保持、结论搬运全部因前件不成立而真。

原律仍可良型，词汇和历史范围也可以写全，实际却没有任何现场状态被解释。

因此至少必须增加：

```text
∀ x, TargetInit x →
  ∃ s, ModelInit s ∧ I x s
```

还需确认实际目标及声明域有实例，避免通过空域自证。

### 反例 B2：把待证目标塞入容许域

令：

```text
D(r) := AllSeasonsViable r
```

那么在这个容许域内，长期可持续性当然成立，也找不到长期不可持续的前缀分裂。

`formal/Dao/Core/FiniteLog.lean:69–82,143–147` 只对给定 `D` 建立结论。

`formal/Dao/Alignment/MultiSeasonRegen.lean:182–189,201–210` 的两海湾反例显式要求 `hAdmA` 与 `hAdmB`。删掉失败海湾就能使该反例不再适用。

所以 `V2:D5` 即使成功，也不足以防止操作者通过定义容许域排除坏轨迹。

`Φ` 必须独立解释为什么目标现实落在 `D` 内，以及排除哪些轨迹具有什么依据。不能使用待证明结论本身来完成这项覆盖。

### 反例 B3：形式上的正确交换不保证宿主覆盖

`formal/Dao/Core/SerialStream.lean:109–124` 的 `Bridge` 要求映射保读出、与步进交换。`bridgeFoldl` 在给定 `hb : Bridge ...` 的前提下提升到有限词列。

`formal/Dao/Core/Unfolding.lean:210–245` 的 `traceMap`、`traceLift`、`projectionExactIff` 同样要求调用者先提供保持或提升证明。

如果宿主存在一条额外的超时重试路径，而模型只描述正常提交，那么正常路径上的交换图即使完全正确，也覆盖不了真实失败路径。

这些 Lean 定理能够复用已建立的对应关系。它们没有自动建立那个关系。

`formal/Dao/Alignment/Refinement.lean:592–615` 的 `runtimePassRefinesKernelViability` 给出了很好的对照。其保证明确要求 `hClosed : Invariant ...` 和 `hInit`，没有把运行时一次通过直接升级成长期安全。

---

## 3.3 真正的循环在哪里？

从 `V2:118,122,142,154` 与 `D15:1210–1242` 可以还原以下潜在实现：

```text
Φ 指定哪些回执支持桥义务
        ↓
ReceiptAdapter 按 Φ 指定的对应关系检查回执
        ↓
回执有效被用来确认 Φ 的对应关系成立
        ↓
Φ 获准签发应用结论或 ActionPermit
```

如果适配器只检查声明内部一致性，而没有独立的目标语义、证据协议和对应证明，这就是自证。

同样的问题也出现在执行侧：

```text
运行引擎生成 Trace
        ↓
运行引擎声明 Trace 符合模型
        ↓
Φ 采用运行引擎提供的声明
        ↓
据此认定该运行引擎实现了模型
```

`V2:156,178` 的 `C09` 输出一致性能够发现部分分歧，但有限实例同答不足以关闭上述循环。

### 非循环的解法

`Φ` 应是**可携带证明与明确未决假设的解释对象**。它本身没有最终签章权。

```text
               不受信的解释生成者
                        │
                 Interpretation
                  /      │      \
                 /       │       \
          形式证明证书   有界检查证书   外部证据与假设
                │        │             │
           M1 核查    独立有限检查器   M3 证据核验
                 \       │             /
                  \      │            /
                  有范围的应用判断
                         │
                 M4 授权与争议协议
                         │
                 M2 执行时强制检查
```

不必为每次活会话构造巨大依值证明项。可以一次证明有限检查器的可靠性，然后逐次核查具体证书。

`formal/Dao/Alignment/Refinement.lean:1084–1100` 的 `cutMaskAndTaintPathMutex` 就提供了这种模式。布尔检查通过后，可得到形式化的 `AirGapCut` 与不可达结论。

但它证明的是证书所描述的 `cert.toGraph`。真实系统有没有漏报写边，仍是独立的建模与取证责任。

这条边界必须保留。

---

# 四、动力系统完整性审计

## 4.1 非确定性与随机性

`V2:69` 的一般关系 `R` 足以描述非确定性。`V2:142` 的确定性引擎可以实现某个选定调度。

问题在于 v2 没有规定两者之间需要保持多强的保证。

`formal/Dao/Core/Unfolding.lean:27–30,109–114,411–419` 明确区分了存在后继、存在轨迹和所有合法步保持不变式。

### 反例 C1：同一个动作有两个合法结果

```text
submit → 成功且安全
submit → 重复提交且违规
```

确定性实现只展示第一条路径，可以通过一次 `D2` 的输出一致性检查。

但安全保证要求第二条路径也受到约束。

更进一步，两个动作分别在不同隐藏状态安全，也不意味着主体能选出统一动作。`formal/Dao/Alignment/ShengshengBoundary.lean:624–667` 的 `obsLosingWithoutPhysLosingWitness` 已正式给出这种反例。

### 仓内已有更合适的统一基础

`formal/Dao/Core/Guarantee.lean:31–62`：

```lean
def Can ... :=
  ∃ a, Enabled (L.move d) s a ∧
    ∀ x, (L.move d).step s a x → p x
```

其 `Matches`、`Simulation`、`Transfers` 明确要求先选择一个可用动作，再覆盖其全部可能后继。

更关键的是 `formal/Dao/Core/Guarantee.lean:202–211` 的 `sameIff`：

```text
Continuation.Same
↔ Transfers M M s t ∧ Transfers M M t s
```

这已经给出了确定性后续同答与一般保证传递的衔接。

**V3 应把 `Guarantee.Simulation` 作为非确定过程中的主接口，将 `Continuation.Same` 收为确定性双向保持特例。**

随机性还需单独处理。同一后继集合中，事故概率 `0.001` 与 `0.5` 不能由关系可达性区分。

`formal/Dao/Analysis/RationalStochasticSlice.lean:229–245,440–458` 已有 `RatFinDist`、`RatFinKernel`、`checkRatEpsQuotient` 和 `ratEpsQuotientCheckSound`。后者提供有明确范围的 `T * ε` 误差界。

V3 应支持有限随机核及其误差证书。该定理的现有陈述针对固定动作迭代，不能直接外推至任意自适应、多主体策略。

---

## 4.2 时间、计算、内存与注意力预算

`V2:69,153` 已要求探针耗时、可计算性和等待后的共同动作。`V1:120` 已区分 `BudgetExhausted` 与数学拒绝。

但预算还没有成为过程状态及跨模块组合的一部分。

### 反例 C2：每项检查都能完成，合起来超过期限

```text
世界剩余时间      8
探针              2
解释证书验证      3
人工复核          2
实际执行          2
合计              9
```

每个模块分别在八个单位内完成，整体干预仍失败。

`formal/Dao/Core/Persistence.lean:903–909,928–934` 的 `CutAt.turnInTimeIff` 实际要求 `t + δ < N`，并有反单调前提。`V2:69` 的简写没有表达完整组合成本。

`formal/Dao/Alignment/TimelyObservation.lean:101–120,267–296` 已提供延迟、能力不足和探针不安全的阻断定理。

`formal/Dao/Analysis/ReadBudget.lean:8–16,23–28` 还表明当前读取会消耗影响后续判断的资源。

V3 需要把预算变成运行态：

```text
Budget = {
  timeRemaining,
  computeRemaining,
  memoryAvailable,
  attentionRemaining,
  revisionReserve
}
```

每次观测、证明检查、消息处理和行动均消耗相应预算。若资源不足，应保持 `未`、暂停或进入已证明可行的保守动作，并明确保护剩余纠错能力。

---

## 4.3 异步并发与迟到回执

这里必须承认 v1 已有部分保护。

`V1:207–214` 明确规定反向失效索引、读写双重重算、幂等键、`Indeterminate`、禁止盲目重试。`V2:157` 要求保留这些机制。

真正欠缺的是它们如何共同定义合法并发历史。

`formal/Dao/Core/Unfolding.lean:149–152,189–201` 的 `productProcess` 与 `traceProductIff` 描述共享动作的同步乘积。不能直接充当异步消息队列的语义。

### 反例 C3：撤回发生在授权之后、外部接受之前

```text
t0  Prepared，证据有效
t1  Authorized
t2  远端收到撤销证据
t3  本地尚未看到撤销，提交动作
t4  网络超时，Indeterminate
t5  撤销通知抵达
t6  远端成功确认迟到
```

此时至少有五个问题没有统一答案：

- 哪个时刻决定授权是否有效？
- 远端已接收、尚未执行时还能不能撤销？
- `Indeterminate` 收到迟到确认后属于哪次提交？
- 旧授权的回执是否能用于新版本动作？
- 应如何判断当时哪个主体真正有机会阻止执行？

`V2:115,121–123,183` 只能记录状态分离及事后通知，尚未给出这些竞争的解决规则。

### 前缀陷阱

`V2:48` 正确要求较长前缀能够恢复较短前缀。

然而，如果系统按照事件发生时间重新排序迟到记录，后来重建的历史可能包含当时主体尚未收到的消息。

`formal/Dao/Core/FiniteLog.lean:71–82,96–102` 的 `PrefixSplit` 与 `splitPassesBad` 表明，两个当时可见历史相同的执行可能有不同的安全结果。事后补齐记录不能倒推出当时有能力区分。

V3 必须分别保留：

```text
eventTime
receivedTime
visibleTo(agent, time)
causalParents
actionId
attemptId
epoch
```

并定义每个主体的历史前缀、事件去重、乱序处理、超时后的对账和授权最终检查点。

本机的仿射 `WorldToken` 不能自行保证远端物理效果只发生一次。宿主若没有对应的幂等与状态查询能力，必须把这部分明确留作外部假设。

---

## 4.4 在途演化与迁移

`V2:72–76` 将演化归为解字、开维、凝结和退。这四项覆盖观察、表达及应用依赖的变化，但没有给出正在运行的过程如何更换规则。

尤其 `V2:74` 引用的 `Continuation.extensionIff` 有严格边界。

`formal/Dao/Core/Continuation.lean:10–12,81–105` 明确要求：

- 新旧语言共享同一个状态空间。
- 原来的操作仍然存在。
- 新操作和问题以和类型加入。
- 检查所有旧等价状态对。

它无法直接证明状态类型替换、旧转移删除、执行机升级、已有承诺迁移。

### 反例 C4：升级时重置撤销期限

```text
旧版本：承诺 c，截止时间 10，当前时间 9
迁移后：重新创建 c，新的截止时间 19
```

新旧系统都可能满足各自的局部期限规则。升级本身却使原承诺延期。

另一个反例是旧版本已经 `Submitted`，新版本恢复状态时只保留 `Prepared`，因而再次提交。

### 可复用的仓内基础

- `formal/Dao/Core/Guarantee.lean:180–199` 的 `transfersIff`、`trans` 支持不同系统间正向保证及组合。
- `formal/Dao/Core/Handoff.lean:52–69,106–115` 的 `Covers`、`handoffIff` 支持从实际可达记录交接，并允许后续动作和传感器改变。
- `formal/Dao/Alignment/ShengshengSkeleton.lean:89–115` 的 `ObligationSpec`、`ObligationProcessValid` 已要求未履行义务不能静默删除，触发时间与截止时间不能重置。

V3 要增加独立的版本迁移关系：

```text
Migrate : State_v → State_v' → Prop
```

至少检查历史可追溯、未决动作对应、资源与期限守恒、未履行义务、撤销权限，以及声明范围内的后续保证传递。

无法提供这些条件时，继续由旧版本处理在途动作，或暂停新动作并进入对账。不能把 `UseDecl` 退场当成过程迁移已经完成。

---

## 4.5 `M4` 仍然只是权限词汇，尚未形成可争议的治理

`V2:117,154` 提出四个独立关系：

```text
Authorized(i,a,h)
Committed(i,c,h)
Affected(j,a,h)
CanRevoke(i,c,h)
```

这是必要的分离，但仍有一个长久以来的项目风险——把需要解释的有效能力写成输入谓词。

`AGENTS.md:31–37,62–66` 正面要求审查这种替换。

### `BrakeReview` 已经击穿这种理解

`formal/Dao/Alignment/CoAlignment.lean:396–434,457–468` 的原过程含有 `.quorumRevoke`，也包含 `quorumVotes` 与 `quorumThreshold`。调用刹车会将票数清零，四个动作中没有增加票数的转移。

`formal/Dao/Alignment/BrakeReview.lean` 给出了完整边界：

| 行号与定理 | 直接结论 |
|---|---|
| `35–73` `belowQuorumStays`、`noQuorumAfterInvocation` | 正门槛下，启用后所有可达状态都无法表决撤销 |
| `78–107` `releaseStepMustBeSunsetTick` | 解除只能来自到期的 `.tick` |
| `165–178` `releaseTraceRequiresTick` | 每条解除轨迹需要 `.tick`，且没有 `.quorumRevoke` |
| `182–186` `recoveryExists` | 恢复路径存在，仅靠 `brakeSafe` 即可 |
| `198–216` `repeated`、`possibleVersusInevitable` | 同一状态下既有恢复路径，也有永远重复启用的无限运行 |

`formal/Dao/Core/Persistence.lean:1003–1006` 的 `OpenFuture` 实际是：

```text
∀ 可达状态 t，t 安全 ∧ ∃ 可达恢复状态 u
```

它不保证有人具备促成恢复的能力，也不保证所有容许调度最终恢复。

### 对 v2 的直接判决

即使数据库里：

```text
CanRevoke(受影响者, c, h) = true
```

仍然可能发生：

- 受影响者没有及时看到证据。
- 没有提出异议的可执行动作。
- 没有参与表决或累计票数的转移。
- 执行者可以无限重置复核期限。
- 独立复核渠道实际上受被审对象控制。

`V2:D7` 检查到事后通告，仍不足以发现上述所有失败。

### V3 必须分别核验四个层次

| 层次 | 应当交出的证据 |
|---|---|
| 名义权利 | 谁被授予提出异议、暂停、撤回、复核或改制的资格 |
| 实际可行 | 依据其当时可见的历史，是否存在可执行且付得起的动作 |
| 持续可行 | 后续事件和规则变化是否保留该项权利 |
| 程序活性 | 在明确调度、期限与公平假设下，是否最终获得处理 |

`formal/Dao/Alignment/ShengshengSkeleton.lean:734–766` 的 `persistentCompatOp` 与 `persistentCompatibilityIff` 已经要求全部应保留的权利在后续观察状态上受到维护。

`formal/Dao/Alignment/ShengshengBoundary.lean:2012–2035` 的 `erosionRefutesTimelyCorrection` 进一步证明，纠错资源被消耗到期限之后，及时修正可以变得不可能。

这两项比单独的 `CanRevoke` 更接近 `AGENTS.md:18,24,64–71` 所要求的实际治理能力。

---

# 五、V3 所需的具体架构

## 5.1 保留四项责任，重新规定边界

建议保留 `M1–M4` 命名，撤回其已证明不可约、完备或严格正交的宣称。`V2:108–120` 给出了责任划分，但没有交出不可约性证明。`D13:228` 自身也承认存在进一步合并的可能。

| 模块 | V3 核心责任 | 必须提供的接口 |
|---|---|---|
| `M1 Form` | 纯形式证明、过程性质、证书检查器可靠性 | `Check`、`Instantiate`、`ProofCertificate`、形式依赖 |
| `M2 Process` | 世界转移、交互、扰动测量、资源、调度、真实执行 | `Process`、`Run`、`Channel.move`、`Commit`、`Migrate` |
| `M3 Observation` | 事件记录、主体可见历史、后验范围、证据及失效 | `Channel.report`、`Range`、`after`、`PrefixSplit`、`Receipt` |
| `M4 Governance` | 规范来源、授权、争议、制动、恢复与规则修订 | `GovernanceProcess`、`RequiredRights`、`ReviewDeadline` |
| `Φ` | 连接以上责任的显式解释及其证明义务 | `Interpretation`、`Admissible`、`Transport`、`RemainingObligations` |

关键变化是让 `M2` 与 `M3` 共享真实转移，而 `M4` 的规则同样作为可演进过程接受 `M2/M3` 的可达性与可见性检查。

规范目标仍须独立给出。动力学可以证明某项权利是否实际可行，不能自行确定谁应拥有该权利。依据为 `AGENTS.md:70–71`、`D15:902–929`。

---

## 5.2 将 `Φ` 改成受检查的证书接口

建议 V3 至少固定如下结构。以下为规格草案。

```text
Interpretation {
  formalModel
  targetModel
  faceId
  rootId
  targetClaim
  admittedDomain

  initialCoverage
  stateRelation
  actionRelation
  observationRelation
  premiseBindings

  stepSimulation
  observationPreservation
  conclusionTransport
  continuationCertificate

  evidenceDependencies
  externalAssumptions
  validityWindow
  modelEpoch
  checkerIdentity
  remainingObligations
}
```

五项义务应分别接受可检查证书，外加三项前置条件。

1. **非空与覆盖**：目标实例真实存在，全部声明初态和所声称覆盖的环境动作有对应。
2. **非循环**：证明、映射、容许域与证据依赖不能以当前目标结论充当自身依据。
3. **实例身份与时效**：所有现实绑定具有独立身份、版本和失效条件。

准入结果至少要区分：

```text
FormallyProved
CheckedOnFiniteDomain
ExternallyAssumed
EmpiricallySupported
Unresolved
Refuted
```

多种状态可以同时出现在同一解释的不同义务上。

任何 `ExternallyAssumed` 都应留在最终结论的条件中。若规范允许带风险行动，`M4` 可以明确授权承担该风险，但不得改变其证据等级。

---

## 5.3 受信基础必须明确终止

建议采用三种受限检查路径。

| 路径 | 谁检查 | 保证边界 |
|---|---|---|
| 形式证明 | Lean 或 `KERNEL-0⁻` | 给定类型和语境下成立 |
| 有限过程证书 | 经形式证明可靠的有限检查器 | 给定载体、动作、范围和版本下成立 |
| 外部事实 | 独立协议、可重跑适配器及具名责任主体 | 给定来源、观测条件和时间窗内的支持程度 |

解释生成器、搜索、脚本和模型提议可以保持非受信。

执行时，必须有一个能够阻止越权提交的最小强制路径。它负责核对证书身份、版本、时效、授权与未消费令牌，不能仅依赖调用者报告已经检查过。

`formal/Dao/Core/Observation.lean:726–774` 的 `WriteClosure`、`AirGapCut` 与 `airgapCutPreservesExternalPassthrough` 可以用来审计检查者是否受提议者写入控制。

这仍然需要显式承认部署程序、事件采集以及现实图谱完整性的信任假设。V3 不应承诺通过数学证明消除全部外部信任。

---

## 5.4 建立统一运行状态与升级规则

建议运行态至少包含：

```text
RuntimeState {
  world
  epistemicStates
  agentHistories
  pendingMessages
  pendingActions
  evidenceLedger
  obligations
  governanceState
  resources
  clock
  epoch
}
```

所有真实事件都进入一个带版本的转移关系，包括：

```text
Send / Receive / Correct / Challenge
Probe / Observe / Timeout / Reconcile
Authorize / Submit / Confirm / Revoke
InvokeBrake / CastVote / Review / Release
Upgrade / Migrate / Retire
```

需要分别规定哪些事件可以交换次序、哪些事件必须保持因果关系、哪些事件对外产生不可撤销的效果。

普通有限交互用 `Trace`，开放运行用 `Run`，行动保证用 `Guarantee`，观察交接用 `Handoff`，版本迁移使用显式的跨模型关系。

这条路线可直接接回 `formal/Dao/Core/Unfolding.lean:73–75,340–376`、`formal/Dao/Core/Guarantee.lean:58–62,196–211` 和 `formal/Dao/Core/Handoff.lean:52–69,106–115`。

---

## 5.5 为 `M4` 增加真正可执行的修订协议

建议把以下规则作为最小治理规格，具体门槛留给领域规范决定。

- **异议入口**：受影响者可以提出异议，附证据不足时也允许提交，系统必须记录其未决状态。
- **紧急制动**：声明谁可以触发、依据何种可见风险、影响范围、期限及解除条件。
- **独立复核**：存在实际的提议、送达、投票、计票、裁决动作。复核者及其证据通道受写入隔离保护。
- **防无限续期**：重复启用不得自动重置原复核期限。续期需要新的理由及独立授权。
- **恢复与覆盖**：解除制动、拒绝解除及紧急覆盖都要留下可追溯依据。
- **改变规范**：允许对目标、门槛、授权主体及治理规则本身提出修订，保留旧版本和既有承诺。
- **资源保障**：独立保留复核时间、算力、注意力及必要的行动资源。

这些规则应在 `BrakeReview` 的同一反例上重新接受检验。只增加 `CastVote` 名称还不够，必须证明在相应认识与调度条件下确实可以推进到有效裁决。

---

# 六、V3 首批验收与停机条件

保留 `V2:175–183` 的 `D1–D7`，补入以下八项有明确输赢的判别。

| 编号 | 反例 | 通过条件 |
|---|---|---|
| `D8` | 两次同值、不同来源的测量 | 单独撤回一份证据，只影响真实依赖它的应用 |
| `D9` | `face=fst`，`embed` 翻转布尔值 | 即使 `Same` 和更新封闭均成立，也拒绝错误封口 |
| `D10` | 测量消耗最后的可繁殖库存 | 在测后状态重新评价行动，禁止用旧状态授权 |
| `D11` | `I=False` 或 `D=目标成立的轨迹` | 拒绝空洞或循环的解释证明 |
| `D12` | 同一动作同时有安全和违规后继 | 单条成功执行不能取得全称安全保证 |
| `D13` | 授权、撤回、超时、成功确认乱序到达 | 不重复落刀，能够重建每个主体当时所见 |
| `D14` | 在途升级重置承诺期限或丢失提交状态 | 拒绝迁移，或显式继续旧版本处理 |
| `D15` | 正门槛制动后表决不可达、反复续期 | 区分名义权限、可达恢复和受保障的最终复核 |

另以一次可打断、多轮、双方更新解释的真实对话贯穿这些判别，检验更正是否实际改变下一次行动。

**建议实施顺序：**

1. 先用现有 Lean 的 `Guarantee`、`Handoff`、`TimelyObservation`、`ShengshengSkeleton` 建立最小解释与运行原型。
2. 在同一个原型上验证上述反例，明确哪些义务已经机械化，哪些仍需外部担保。
3. 将其与普通 Lean 加轻量证据账本进行同任务比较。
4. 只有明确证明新核带来独立增量后，才启动 `KERNEL-0⁻`。

这也符合 `V2:164–169,185–189` 的停机精神，以及 `D15:1331–1337` 对额外受信基础必要性的质疑。

---

# 七、最终判断

**v2 最需要修正的是「统一」的判据。**

统一源码、一个解释接口或一个运行引擎，都不能自行保证主体在真实处境中仍拥有理解、反驳、修订和改变行动的能力。

仓内已有三条可以直接承担 V3 主干的更强结构：

1. `Guarantee.Simulation` —— 换一个实现后，原来能保证的结果是否仍能保证。
2. `Handoff.Covers` —— 换一个主体或观察通道后，凭实际留下的记录还能否接续行动。
3. `PersistentCompat` —— 过程继续展开时，必须保留的权利是否依然实际可行。

分别见 `formal/Dao/Core/Guarantee.lean:35–62`、`formal/Dao/Core/Handoff.lean:52–69`、`formal/Dao/Alignment/ShengshengSkeleton.lean:734–766`。

建议把这三条关系与 `Φ` 结合起来，让 V3 的核心原问成为：

> **当解释、信息、执行者和规则都可能变化时，原来依据什么作出的承诺，后来由谁凭什么仍能履行、质疑或及时改变？**

在这个问题得到可核验的回答之前，Foundation III 应保持为待检验的架构假说。

---

**审计执行声明：** 已直接读取全部八份指定文件，并按交叉引用核对必要的相关文档及 Lean 源码。未读取 `17a-*`、`17b-*`，未创建或修改任何文件，未执行 Git 操作，未运行测试、构建或全量检查。本文是独立的只读源码与规格审计，新增反例属于数学推演，尚未进行机器验证。

---

## 第二部分 · 仓库引用与算例的直接核验记录（Verification Notes）

以下全部核验均在 Codex Astra 运行完成后，于当前工作区（`HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`）通过直接逐行读码与手算独立复核，所有链接均为经核验的相对路径。

| 核验项 | Astra 所引文件、符号与行号 | 直接复核结果 |
|---|---|---|
| **总纲与蓝图族** | [`AGENTS.md`](../../../AGENTS.md#L18-L71)、[`16-unified-picture-and-blueprint-v2.zh.md`](16-unified-picture-and-blueprint-v2.zh.md#L48-L189)、[`12-complete-topo-dynamics.zh.md`](12-complete-topo-dynamics.zh.md#L20-L253)、[`13-fundamental-categories.zh.md`](13-fundamental-categories.zh.md#L123-L228)、[`14-foundation-tension-audit.zh.md`](14-foundation-tension-audit.zh.md#L99-L153)、[`15-deep-review-astra.zh.md`](15-deep-review-astra.zh.md#L902-L1337)、[`NATIVE-WEN-BLUEPRINT.zh.md`](NATIVE-WEN-BLUEPRINT.zh.md#L109-L214) | **核实无误**。`V2:114–123,158` 确删除核内 `Posit`/`Wall`/`posit_cone` 并未给出替代 `BindingId` 与依赖闭包规则；`V1:109–120` 确由 `posit_id` 区分同类型实例并核对 `inferred_cone == declared_cone`；`V1:207–214` 确含反向索引、双校验、`Indeterminate` 保留与 `Prepared→Authorized→Submitted→Confirmed\|Failed\|Indeterminate`；`D15:1091–1094` 确声明其为「建议的数学规格轮廓，并非已经存在或已通过核验的代码」。 |
| **去 `Posit`/`Wall` 与 `BayTraj` 字段展开** | [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L116)（`BayTraj`, `bayStockConservation`）、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L429-L447)（`toBayTraj`）、[`CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（`WallTaint`, `WallTaint.join`, `partialExecBlockedFromPureS1`） | **核实无误**。`BayTraj`（L105–110）含 `stock`、`harvest`、`regen`、`harvestLe`、`balance`，而 `bayStockConservation`（L114–116）确实仅引用 `b.harvestLe k`；`toBayTraj`（L429–447，Astra 写 `429–446` 略少 1 行 `end`）确单向从 `FisheryParams` 构造 `BayTraj`；`D12` L77 确引用 `WallTaint.join`，而 `CoproductAndCovering.lean` L671–686,794–800 确含 `hasEff` 并证 `partialExecJoinNeverPureS1`。 |
| **测量反作用与可复用通道** | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L306-L310)（`modalChartStep`）、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L207-L211)（`preCutProbeRestoresShared`）、[`QuantumExactSlice.lean`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean#L312-L331)（`ludersStep2`, `nonCommutingLudersDisturbs`, `commutingLudersPreservesDiag`）、[`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L88-L120)（`ProbeSpec`, `TimelyOK`）、[`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean#L19-L40)（`Range`, `Channel`, `after`, `observed`）、[`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L85-L87) 与 [L529–549](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L529-L549)（`ObsChannel`, `ObsNext`, `obsPreserves`） | **核实无误**。`modalChartStep`（L309–310）确原样复制 `st.1`；`QuantumExactSlice.lean`（L320–337）确证明 `ludersStep2` 对 `plusState` 产生扰动而保持 `diagStateQ`；`TimelyOK`（L101–104）确在原态 `s` 上判定 `OK s a`；`Channel`（`Handoff.lean` L24–26）确通过 `move` 与 `report` 联合构造 `after`（L33–34）。 |
| **`lossyFaceSeal` 反例 A5** | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L301-L304)（`lossyFaceSeal`）、[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L383-L386)（`exactSealIffNoFiberSplit`）、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean#L26-L79)（`Same`, `exactSummaryIffSame`） | **手算与源码核实无误**。取 `S = Bool × Bool`、`face (x, y) = x`、`step s a = s`、`P (x, y) ↔ x = true`、`embed b = (!b, false)`：`face` 相同则 `P` 相同，且 `step = id` 故 `Continuation.Same` 与摘要更新封闭均成立，`embed` 亦为单射；但 `inner = (true, true)` 满足 `P` 而 `lossyFaceSeal face embed _ inner = embed (face inner) = (false, false)` 不满足 `P`。现有 `Continuation.Same` 与 `exactSealIffNoFiberSplit` 均未约束 `embed` 满足 `face (embed z) = z` 或 `Same step ask s (embed (face s))`。 |
| **1D 活串行交流与反例 A6** | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean#L26-L211)（`runUnder`, `bareStreamExactIffKeyIndep`, `Synced`, `syncedIffJointReset`, `Bridge`, `bridgeFoldl`, `surjectiveStreamNeverSyncs`, `surfaceSyncAllowsDecisionConflict`）、[`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L340-L376)（`Run`, `runsRelated`） | **手算与源码核实无误**。`surjectiveStreamNeverSyncs`（L171–180）确量化「单一固定词列 `ws` 重置所有初态」（依赖 `syncedIffJointReset`），不排除依赖历史与对端态的自适应协议 `w = x xor y, y' = y xor w = x`；`s ↦ 2*s` 在 `Nat` 上单射非满射且将奇偶读出重置为偶数，说明「非单射商压缩」并非同步重置唯一机制。 |
| **`Φ` 核验边界与空/循环反例 B1–B3** | [`Unfolding.lean`](../../../formal/Dao/Core/Kernel/Unfolding.lean#L23-L37) 与 [L210–245](../../../formal/Dao/Core/Kernel/Unfolding.lean#L210-L245)（`Process`, `Trace`, `traceMap`, `traceLift`, `projectionExactIff`）、[`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean#L26-L32) 与 [L101–105](../../../formal/Dao/Core/Kernel/Continuation.lean#L101-L105)、[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L210)、[`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L69-L147)、[`Refinement.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L592-L615) 与 [L1084–1100](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1084-L1100)（`runtimePassRefinesKernelViability`, `cutMaskAndTaintPathMutex`） | **核实无误**。`Refinement.lean` 确证明有界布尔检查器（如 `checkCutMask cert = true`）可推出 `AirGapCut cert.toGraph ...`，但对象仍是 `cert.toGraph`；`runtimePassRefinesKernelViability` 确要求显式 `hClosed : Invariant ...` 与 `hInit`；`twoBaySeasonOneSplit`（`MultiSeasonRegen.lean` L182–189）确以外部传入的 `hAdmA`, `hAdmB` 为前提。 |
| **非确定性、随机、预算与异步/迁移** | [`Guarantee.lean`](../../../formal/Dao/Core/Kernel/Guarantee.lean#L31-L62) 与 [L180–211](../../../formal/Dao/Core/Kernel/Guarantee.lean#L180-L211)（`Can`, `Matches`, `Simulation`, `Transfers`, `transfersIff`, `sameIff`）、[`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean#L52-L115)（`Covers`, `fromCoverage`, `handoffIff`）、[`RationalStochasticSlice.lean`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L229-L245) 与 [L440–458](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean#L440-L458)（`RatFinDist`, `RatFinKernel`, `checkRatEpsQuotient`, `ratEpsQuotientCheckSound`）、[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)（`CutAt.turnInTimeIff`）、[`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L267-L296)（`lateProbeRefutesCorrection`, `agencyShortfallRefutesCorrection`）、[`ReadBudget.lean`](../../../formal/Dao/Analysis/Decision/ReadBudget.lean#L8-L28)（`turn`）、[`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L89-L115)（`ObligationSpec`, `ObligationProcessValid`）、[`ShengshengBoundary.lean`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L624-L667)（`obsLosingWithoutPhysLosingWitness`） | **核实无误**。`Guarantee.sameIff`（L208–210）确将 `Continuation.Same` 刻画为确定性系统上的双向 `Transfers`；`ObligationProcessValid`（`ShengshengSkeleton.lean` L108–115）确包含 `nonResettable` 与 `clockUnitStep`；`ShengshengBoundary.lean` L661–667 确证 `obsLosingWithoutPhysLosingWitness`（辅助定义 `altCellSys` 始于 L628）；`CutAt.turnInTimeIff`（`Persistence.lean` L928–930）确要求 `t + δ < N` 且依赖 `AntitoneNat`。 |
| **`M4` 可争议性与 `BrakeReview` 边界** | [`CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L396-L468)（`BrakeAction`, `ConstitutionalBrakeState`, `constitutionalBrakeProcess`）、[`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean#L35-L216)（`belowQuorumStays`, `noQuorumAfterInvocation`, `releaseStepMustBeSunsetTick`, `releaseTraceRequiresTick`, `recoveryExists`, `repeated`, `possibleVersusInevitable`）、[`Persistence.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)（`OpenFuture`）、[`ShengshengSkeleton.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean#L734-L766)（`persistentCompatOp`, `PersistentCompat`, `persistentCompatibilityIff`）、[`ShengshengBoundary.lean`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2012-L2035)（`erosionRefutesTimelyCorrection`）、[`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean#L726-L774)（`WriteClosure`, `AirGapCut`, `airgapCutPreservesExternalPassthrough`） | **核实无误**。`constitutionalBrakeProcess`（`CoAlignment.lean` L421–468）在 `.invokeBrake` 时置 `quorumVotes := 0` 且无任何递增 `quorumVotes` 的转移；`BrakeReview.lean` 确证明正门槛下 `.quorumRevoke` 不可达（L64–73）、释放必经 `.tick`（L78–107,165–178）、以及同一状态 `active` 既满足 `OpenFuture` 又存在永不释放的 `repeated` 运行（L198–216）；`erosionRefutesTimelyCorrection`（L2018–2035）确证明侵蚀耗尽 `agency` 至修订成本以下时及时修正不可行。 |

*核验口径说明：本核验为基于仓库当前 `HEAD` 的静态只读逐行核对与手算反例复核；依只读审阅分工，未运行 Lean/Cargo 编译、测试或全量门禁，全量检验留待阶段末统一执行。*
