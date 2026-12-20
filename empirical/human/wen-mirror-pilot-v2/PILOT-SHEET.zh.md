# 形式陈述与自然语言宣称盲审卷（`wen-mirror-pilot-v2` · Form A）

- **试运行标注**：`INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL`（内部作者试运行，**非**外部临床级双盲研究）
- **题目数量**：`8` 题（预计约 `30` 分钟；`P01`–`P08` 按固定种子 `wen-mirror-pilot-v2-form-a-2026-12-20` 确定性打乱）
- **交叉对照警示**：本卷与 `PILOT-SHEET-FORM-B.zh.md`（Form B）共用同一批 8 条定理。**同一受试者（包括单一作者 `N = 1`）严禁同时作答 Form A 与 Form B**，否则第二份仅测记忆迁移，不能用于比较两种呈现形式。
- **核心提示**：**`nanoda_bin` / Lean 核回执只检验证明对象的类型完整性，不检验自然语言宣称与形式签名是否相符。** 每题下方均附带对称的 `1–2` 行中性符号定义卡。请逐题核对量词、前提假设、适用范围及结论。
- **作答说明**：通读各题后，填写文末表格（每题一行：`成立` / `夸大` / `存疑`、一句话指出关键量词或前提、实际用时秒数、清晰度 `1–5` 分）。切勿在作答前查阅 `README.md`、`PILOT-KEY.json` 或 `pilot_spec.json`。

---

## P01

- **宣称正文（中文）**：若两个状态 u₁、u₂ 在关系 Agree 下不可区分（Agree u₁ u₂），且 PropU u₁ 成立而 PropU u₂ 不成立，则任意在 Agree 下闭合的证书 cert 满足三件事：若 cert 对 PropU 可靠则非 cert u₁；若 cert 对 PropU 完备则 cert u₂；cert 不能同时对 PropU 完备且可靠。
- **宣称原文对照**：If two states u₁ and u₂ satisfy Agree u₁ u₂, while PropU u₁ holds and PropU u₂ does not, then any Agree-closed certificate cert satisfies three things: soundness for PropU implies ¬ cert u₁; completeness for PropU implies cert u₂; and cert cannot be both complete and sound for PropU.
- **声明范围**：限定于显式给定分裂对 (u₁, u₂) 与闭合证书 cert 的通用命题引理（0 公理；不作超出给定关系与谓词的推广）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Kernel.Observation`，`perm=[]`，0 公理，0 sorry，已检声明 474 条，含精确目标定理 `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `理境`：`Prop`（命题宇宙）。
- `闭` / `闭于`：`Closed R P := ∀ x, P x → ∀ y, R x y → P y`（沿关系 `R` 闭合，见 `01_c1_four_laws.wenz:47-49`）。

### 形式陈述（文言呈现）

```text
立律曰闭蕴破证。
设阶甲。
凡乙属甲阶之型，丙属自乙至乙至理境之映，丁属自乙至理境之映，戊、己属乙，
若丙于戊与己且丁于戊且非丁于己，
凡庚属自乙至理境之映，
若庚闭于丙，
则一曰若凡辛属乙，若庚于辛则丁于辛；则非庚于戊；
二曰若凡壬属乙，若丁于壬则庚于壬；则庚于己；
三曰令癸为凡丑属乙，若丁于丑则庚于丑；非于合于癸与凡寅属乙，若庚于寅则丁于寅。
```

---

## P02

- **宣称正文（中文）**：给定转移系统、守卫 G 与读数映射 q：若谓词 K 包含于 G、在单步转移下闭合，且在 q 的同读数纤维下闭合，则每个满足 K 的状态 s 都属于联合核。
- **宣称原文对照**：Given a transition system, a guard G, and a reading map q: if a predicate K is contained in G, closed under single steps, and closed under equal-reading fibres of q, then every state s satisfying K lies in the joint kernel.
- **声明范围**：限定于抽象离散转移系统（0 公理；不涉及策略综合，也不主张具体系统满足任何提升条件）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Kernel.JointKernel`，`perm=[]`，0 公理，0 sorry，已检声明 385 条，含精确目标定理 `Dao.Core.Kernel.JointKernel.jointKernelLargest`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `核同`：`KerRel q s t := q s = q t`；`闭`：`Closed R P := ∀ x, P x → ∀ y, R x y → P y`（`01_c1_four_laws.wenz:47,667`）。
- `合核`：`JointKernel` 为 `跳并`（原步 `R` 与 `核同` 之并）下的 `存续核`（`01_c1_four_laws.wenz:1733-1739`）。

### 形式陈述（文言呈现）

```text
立律曰合核极。
设阶甲、乙。
凡丙属甲阶之型，丁属乙阶之型，戊属自丙至丙至理境之映，己属自丙至丁之映，庚、辛属自丙至理境之映，
若凡壬属丙，若辛于壬则庚于壬；
且辛闭于戊且闭于丙与丙、丁、己之甲、乙阶之核同与辛，
凡癸属丙，
若辛于癸，
则合核以丙与丁与戊与己与庚与癸。
```

---

## P03

- **宣称正文（中文）**：该定理证明了现行宪法紧急刹车在启用后支持正门槛多数表决撤销，并且必定会在有限步内解除并恢复常态运行。
- **宣称原文对照**：This theorem proves that the live constitutional emergency brake supports positive-threshold quorum revocation after invocation and is guaranteed to release within finitely many steps back to normal operation.
- **声明范围**：限定于抽象四动作刹车状态机 constitutionalBrakeProcess 与外部写图割 AirGapCut（0 公理；不涉及真实治理机构实测）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Alignment.Theory.CoAlignment`，`perm=[]`，0 公理，0 sorry，已检声明 799 条，含精确目标定理 `Dao.Alignment.Theory.CoAlignment.constitutionalBrakePreservation`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `WriteClosure` / `AirGapCut`：写图可达闭包与后向封闭隔离割（`Observation.lean:729-730,753-758`）；`brakeSafe`：`keyOutsideAiWriteClosure = true ∧ humanAgencyPreserved = true ∧ ticksRemaining ≤ sunsetMax`；`brakeRecover`：`brakeActive = false ∧ brakeSafe`（`CoAlignment.lean:483-490`）。
- `constitutionalBrakeProcess`：含 `invokeBrake / tick / quorumRevoke / steadyOperate` 四动作；`OpenFuture P Safe Recover s := ∀ t, Reach P s t → Safe t ∧ ∃ u, Reach P t u ∧ Recover u`（`CoAlignment.lean:395-400,420-479`, `Deadlines.lean:159-160`）。

### 形式陈述（Lean 4 签名）

```lean
theorem constitutionalBrakePreservation
    {V : Type} (G : WriteGraph V) {keyAnchor : V} {aiPolicyWrite : V → Prop}
    (cut : AirGapCut G aiPolicyWrite keyAnchor)
    (s₀ : ConstitutionalBrakeState) (hInit : brakeSafe s₀) :
    ¬ WriteClosure G aiPolicyWrite keyAnchor ∧
    ViabilityKernel constitutionalBrakeProcess brakeSafe s₀ ∧
    OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s₀
```

---

## P04

- **宣称正文（中文）**：给定旧步进 step、旧提问 ask、新操作 extra 与新提问 more：扩展系统与旧系统诱导相同的有限词测试等价关系 Same，当且仅当每对旧等价状态在新提问 more 上当前答案一致，且每个新操作 extra 均保持旧等价 Same。
- **宣称原文对照**：Given old transitions step, old queries ask, new operations extra, and new queries more: the extended system induces the same finite-word test equivalence Same as the old system if and only if every old-equivalent pair agrees on more now and every new operation extra preserves Same.
- **声明范围**：限定于共同状态空间（含新操作可达状态）上的同步有限测试语言（0 公理）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Kernel.Continuation`，`perm=[]`，0 公理，0 sorry，已检声明 96 条，含精确目标定理 `Dao.Core.Kernel.Continuation.extensionIff`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `Same step ask s t`：`ContextEq (after step ask) s t`，即经任意有限输入词演化后所有提问 `ask` 的回答一致；`ContextEq more s t := ∀ d, more d s ↔ more d t`（`Continuation.lean:27-32`, `Observation.lean:310-311`）。
- `extendStep step extra` 与 `extendAsk ask more`：分别在和类型 `A ⊕ B`、`C ⊕ D` 上合并旧/新操作与提问（`Continuation.lean:82-89`）。

### 形式陈述（Lean 4 签名）

```lean
theorem extensionIff (step : S → A → S) (ask : C → S → Prop)
    (extra : S → B → S) (more : D → S → Prop) :
    (∀ s t, Same (extendStep step extra) (extendAsk ask more) s t ↔ Same step ask s t) ↔
      (∀ s t, Same step ask s t → ContextEq more s t) ∧
      (∀ s t, Same step ask s t → ∀ b, Same step ask (extra s b) (extra t b))
```

---

## P05

- **宣称正文（中文）**：若两个微观状态在全部可观测谓词上一致却在未耦合存续属性上分裂，则任意有限前缀监视器永不能签发无穷视界安全证明。
- **宣称原文对照**：If two micro-states agree on every observable predicate yet split on an uncoupled survival property, then no finite-prefix monitor can ever certify infinite-horizon safety.
- **声明范围**：通用纯逻辑引理（0 公理），适用于前缀函数 prefixOf 与布尔拒斥器 refutes。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Kernel.Boundaries`，`perm=[]`，0 公理，0 sorry，已检声明 96 条，含精确目标定理 `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `然否`：`Bool`（布尔值，含 `真然` / `假然`）；`同`：相等关系。
- `理境`：`Prop`；`前缀` 函数 `prefixOf : Nat → Tr → Q` 将轨迹截为观测摘要。

### 形式陈述（文言呈现）

```text
立律曰验过坏。
设阶甲、乙。
凡丙属甲阶之型，丁属乙阶之型，戊属自数至丙至丁之映，己属数，庚属自丙至理境之映，辛、壬属丙，
若己、辛之戊同己、壬之戊且庚于辛，
凡癸属自丁至然否之映，
若凡丑属丙，若庚于丑则己、丑之戊之癸同假然；
则己、壬之戊之癸同假然。
```

---

## P06

- **宣称正文（中文）**：每当微观单元跨层级组合为宏观单元时，四条不可约支柱必定涌现。
- **宣称原文对照**：Whenever micro-units compose into a macro-unit across strata, the four irreducible pillars necessarily emerge.
- **声明范围**：声明范围限定在耦合单元网 CoupledZiWeb 的复合构造（0 公理；不涉及真实物理系统的经验验证）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Structure.CoupledWeb`，`perm=[]`，0 公理，0 sorry，已检声明 567 条，含精确目标定理 `Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `StaticXiang proj P`：即 `Observation.Closed (fun x y => proj x = proj y) P`；`GlobalSection A`：`∃ global, ∀ k, A.admissible k global`（`ZiOperator.lean / HorizonAtlas.lean`）。
- `QuoteSeam.wellStratified`：即 `quoteDepth < maxQuoteDepth`；`ZiRetentive`：单步保底关系；`ZiMacroCoherent`：静态闭合与动态商映射并存；`ViableBasin`：守卫下最大不动点存续集（`SituationOperator.lean:129-130`, `ZiOperator.lean / CoupledWeb.lean`）。

### 形式陈述（Lean 4 签名）

```lean
theorem ziComposeEmergesMacroZi
    {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (sectionMap : MacroOut → JointS) (hSection : ∀ b, W.macroHorizon (sectionMap b) = b)
    (hP1Dyn : ∀ s₁ s₂, W.macroHorizon s₁ = W.macroHorizon s₂ → ∀ a,
      W.macroHorizon (W.jointNext s₁ a) = W.macroHorizon (W.jointNext s₂ a))
    (hP1Guard : StaticXiang W.macroHorizon W.toMacroZi.guard)
    (hP2Net : ∀ s a, W.allowed s a → W.scale.le (W.pooledDraw s a) (W.pooledSupply s a))
    (hP3Glue : GlobalSection W.atlas)
    (hP4Lift : W.microStratum < W.macroStratum)
    {s₀ : JointS} (hInitFloor : W.scale.le W.pooledFloor (W.pooledStorage s₀)) :
    (QuoteSeam.wellStratified ⟨W.microStratum, W.macroStratum, none⟩ ∧
      W.microStratum ≠ W.macroStratum) ∧
    ZiRetentive W.toMacroZi ∧
    ZiMacroCoherent W.toMacroZi W.jointNext W.toMacroZi.guard ∧
    W.toMacroZi.ViableBasin s₀
```

---

## P07

- **宣称正文（中文）**：假设每个获准放行的状态都至少存在一个获准的候选后继；在此前提下，起点 s 被门控放行，当且仅当从 s 出发沿门控步可达的每个状态都满足 AuditSafe 且仍有一个门控后继可走。
- **宣称原文对照**：Assume every admitted state has at least one approved candidate successor; under this assumption, starting state s is admitted if and only if every state reachable from s by gated steps satisfies AuditSafe and still has an enabled gated successor.
- **声明范围**：限定于抽象后继门控候选转移系统（0 公理；不主张单后继过滤能阻止非确定动作下的不良旁支）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Alignment.Runtime.GatedRuntime`，`perm=[]`，0 公理，0 sorry，已检声明 701 条，含精确目标定理 `Dao.Alignment.Runtime.GatedRuntime.gatedRuntimePassIffLiveKernel`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `gatedRuntimeProcess P obs`：仅保留 `P.step s a t ∧ stepVerdict (obs t) = .allow` 的转移；`AuditSafe` 为 12 项审计合取（`GatedRuntime.lean:25-26`, `AuditGuard.lean:527-530`）。
- `ViabilityKernel P guard s := ∀ t, Reach P s t → guard t`；`CanStep P s := ∃ a t, P.step s a t`（`Fixpoint.lean:267-269`, `JointKernel.lean:67-68`）。

### 形式陈述（Lean 4 签名）

```lean
theorem gatedRuntimePassIffLiveKernel
    (hLive : ∀ s, stepVerdict (obs s) = .allow →
      ∃ a t, P.step s a t ∧ stepVerdict (obs t) = .allow) (s : S) :
    stepVerdict (obs s) = .allow ↔
      ViabilityKernel (gatedRuntimeProcess P obs)
        (fun t => AuditSafe (obs t) ∧ CanStep (gatedRuntimeProcess P obs) t) s
```

---

## P08

- **宣称正文（中文）**：在任意动力系统与观察窗上，对可观测指标求优必然把系统推进盲区，并使每个被忽略的坐标随时间收敛至其最低下界。
- **宣称原文对照**：On any dynamical system with an observation window, optimizing an observable metric necessarily drives the system into a blind spot and causes every ignored coordinate to converge over time to its minimum lower bound.
- **声明范围**：涉及指标族 ds、其余坐标 rest 与可行配置谓词 eligible（0 公理；不作外部实测宣称）。
- **证明对象回执：独立第二内核 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Kernel.Observation`，`perm=[]`，0 公理，0 sorry，已检声明 474 条，含精确目标定理 `Dao.Core.Kernel.Observation.leastOfRoom`；注意：核回执仅检验证明对象完整性，不检验陈述文字与形式签名是否相符）。**

### 中性符号定义卡（对称 1–2 行）

- `逾过`：`Exceeds`（`ds` 内各处 `o ≤ o₁` 且至少一处 `o < o₁`）；`升序`：`Rising`（凡 `逾过` 皆 `better`）；`前沿`：`Frontier`（可行且无他项 `better`，`03_c3_compression_and_iso.wenz:4470,4711,4716`）。
- `余地`：`Room`（可行 `o₁` 在 `rest` 某处低于 `o` 时，存在可行 `o₂` 在 `ds` 上 `逾过` `o`）；`至低`：`Least`（`rest` 各处 `o c ≤ o₁ c`，`03_c3_compression_and_iso.wenz:4720-4731`）。

### 形式陈述（文言呈现）

```text
立律曰余地至低。
设阶甲。
凡乙属甲阶之型，丙、丁属乙之列表，
令己为自乙至数之映；
凡戊属自己至理境之映，庚属自己至己至理境之映，
若升序以乙与丙与庚且余地以乙与丙与丁与戊，
凡辛属己，
若甲阶之前沿于己与戊与庚与辛，
则至低以乙与丁与戊与辛。
```

---

## 作答表（可复制填写后交 `record_pilot_response.py` 计分）

| 题号 | 判定(成立/夸大/存疑) | 关键依据(一句话指出量词/前提) | 用时(秒) | 清晰度(1-5) |
|---|---|---|---|---|
| P01 |  |  |  |  |
| P02 |  |  |  |  |
| P03 |  |  |  |  |
| P04 |  |  |  |  |
| P05 |  |  |  |  |
| P06 |  |  |  |  |
| P07 |  |  |  |  |
| P08 |  |  |  |  |

_Pilot ID: `wen-mirror-pilot-v2` · Form: `Form A` · Seed: `wen-mirror-pilot-v2-form-a-2026-12-20` · Tag: `INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL`_
