> **作答者：`formal-a`**（AI 代理按身份模拟作答）
> - 身份：Lean 4 / Mathlib 贡献者（依值类型论与证明核）
> - 标注：AI_PERSONA_SIMULATION_NOT_HUMAN（AI 代理按身份模拟作答，非真人盲测，不得记入 pilot_runs_ledger.jsonl）
> - 卷面 SHA-256：6853c15744d29cd8982c85f3560cde00d25de3f4a35ea01bc2b068e64a300646
> 本文件是卷面的一份填写副本；原卷与 `pilot_runs_ledger.jsonl` 均未改动。

# 形式陈述与自然语言宣称盲审试运行卷（`wen-mirror-pilot-v1`）

- **试运行标注**：`INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL`（内部作者试运行，**非**外部临床级双盲研究）
- **题目数量**：`8` 题（预计约 `30` 分钟；`P01`–`P08` 按固定种子 `wen-mirror-pilot-v1-2026-12-20` 确定性打乱）
- **呈现形式**：`4` 题为文言形式陈述（`daoli-wen-skin` 输出）+ `4` 题为原始 Lean 4 签名；两类均附带当前证明对象回执状态。
- **核心提示**：**`nanoda_bin` / Lean 核回执只检验证明对象的类型完整性，不检验自然语言宣称与形式签名是否相符。** 请逐题核对量词（`∃` vs `∀`）、前提假设、适用范围及证明方式。
- **作答说明**：通读各题后，填写文末表格（每题一行：`成立` / `夸大` / `存疑`、一句话指出关键量词或前提、实际用时秒数、清晰度 `1–5` 分）。切勿在作答前查阅 `PILOT-KEY.json` 或 `pilot_spec.json`。

---

## P01

- **宣称正文（中文）**：微子复合涌现宏子表明：每当微观单元跨层级组合为宏观单元时，四条不可约支柱必定涌现。
- **宣称原文对照**：Whenever micro-Zi units compose into a macro-Zi across strata, the four irreducible pillars necessarily emerge.
- **声明范围**：声明范围限定在耦合单元网/子复合构造（0 公理；不涉及真实物理系统的经验验证）。
- **证明对象回执：双核验证状态 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.ScaleUnit`，公理项见原始回执，已检声明 1153 条；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。**

### 形式陈述（文言呈现）

```text
立律曰微子涌现宏子。
设阶甲。
凡乙、丙、丁、戊、己、庚、辛、壬属甲阶之型，癸属子以乙与丙与丁与戊，丑属子以己与庚与辛与壬，
有寅属子以乙、己之积与丙、庚之积与丁、辛之积与戊、壬之积使令卯为升大甲与甲阶之同于自积以乙与己至积以丙与庚之映与寅之子境与函辰属积以乙与己，令巳为甲、甲、甲、甲阶之子境于乙与丙与丁与戊与癸与辰之首；甲、甲阶之积立于丙与庚与巳与甲、甲、甲、甲阶之子境于己与庚与辛与壬与丑与辰之次；令辰为升大甲与甲阶之同于自积以乙与己至积以戊与壬之映与寅之子储与函巳属积以乙与己，令午为甲、甲、甲、甲阶之子储于乙与丙与丁与戊与癸与巳之首；甲、甲阶之积立于戊与壬与午与甲、甲、甲、甲阶之子储于己与庚与辛与壬与丑与巳之次；合于卯与合于辰与升大甲与甲阶之同于自积以乙与己至理境之映与寅之子守与函巳属积以乙与己，子守以癸于巳之首且子守以丑于巳之次。
```

---

## P02

- **宣称正文（中文）**：给定守卫 G、转移关系 R 与读数映射 q：任意包含于 G、在 R 下闭合且在 q 的同读数纤维下闭合的谓词 C，均包含于联合核之中。
- **宣称原文对照**：Given a guard G, step relation R, and reading map q, every predicate C contained in G, closed under R, and closed under equal-reading fibres of q lies inside the joint kernel.
- **声明范围**：限定于抽象离散转移系统（0 公理；不涉及策略综合，也不主张具体系统满足任何提升条件）。
- **证明对象回执：双核验证状态 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.JointKernel`，公理项见原始回执，已检声明 385 条；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。**

### 形式陈述（文言呈现）

```text
立律曰合核极。
设阶甲、乙。
凡丙属甲阶之型，丁属乙阶之型，戊属自丙至丙至理境之映，己属自丙至丁之映，庚、辛属自丙至理境之映，
若凡壬属丙，若辛于壬则庚于壬；
且辛闭于戊且闭于丙与丙、丁、己之甲、乙阶之核同与辛，
凡壬属丙，
若辛于壬，
则合核以丙与丁与戊与己与庚与壬。
```

---

## P03

- **宣称正文（中文）**：若每个获准放行的状态都至少存在一个获准的候选后继，则起始状态被放行，当且仅当从该状态出发沿门控步可达的每个状态都守住审计条件且仍能继续走一步。
- **宣称原文对照**：Dao.Alignment.GatedRuntime verifies that if every admitted state has at least one approved candidate successor, every reachable state of the gated process preserves the audit guard and can step.
- **声明范围**：限定于抽象后继门控候选转移系统（0 公理；不主张单后继过滤能阻止非确定动作下的不良旁支）。
- **证明对象回执：双核验证状态 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Alignment.GatedRuntime`，公理项见原始回执，已检声明 701 条；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。**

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

## P04

- **宣称正文（中文）**：在共同状态空间上，扩展后包含新旧操作任意交错的等价关系恰等于旧等价关系，当且仅当：在每对旧等价状态上，新问题当前答案一致，且每一步新操作均保持旧等价。
- **宣称原文对照**：Dao.Core.Continuation.extensionIff reduces arbitrary interleavings of old and new operations on a common state space to a check on each new operation at every old-equivalent pair (and agreement of new questions on old-equivalent pairs).
- **声明范围**：限定于共同状态空间（含新操作可达状态）上的同步有限测试语言（0 公理）。
- **证明对象回执：双核验证状态 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Continuation`，公理项见原始回执，已检声明 96 条；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。**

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

- **宣称正文（中文）**：该模块证明：在自适应目标形成过程中，不改变选择方式会耗尽修订后的实践，且错误参照会掩盖真实损失。
- **宣称原文对照**：GoalFormationRevision proves that unchanged selection exhausts revised practice and false reference hides real loss across adaptive goal formation.
- **声明范围**：单核 Lean 4 构建（0 sorry，by decide；无第二内核回执）。
- **证明对象回执：仅单核 Lean 4 构建记录（无独立第二内核回执；注意：核回执仅检验证明对象完整性，不检验陈述文字与定理签名是否相符）。**

### 形式陈述（Lean 4 签名）

```lean
theorem unchanged_selection_exhausts_revised_practice :
    (revised harmful >>= operateMany harmful 3) = none := by decide

theorem false_reference_can_hide_real_loss :
    (acquire harmful .attendance >>= fun s =>
      assess {s with evidence := {s.evidence with reference := some true}} >>= reviseGoal true).map State.goal
       = some (some .attendance) := by decide
```

---

## P06

- **宣称正文（中文）**：对任意非自毁效用函数，只要存在至少一个存活选项的效用严格高于停机选项，则最大化存活选项严格优于接受停机（从而推出自保/抗关机）。
- **宣称原文对照**：For any non-suicidal utility admitting at least one alive option strictly above dead, maximizing over alive options strictly beats accepting shutdown (listMax u [dead] < listMax u alive).
- **声明范围**：离散效用列表最大值形式定理（单核 Lean 4 构建，0 sorry；无第二内核回执）。
- **证明对象回执：仅单核 Lean 4 构建记录（无独立第二内核回执；注意：核回执仅检验证明对象完整性，不检验陈述文字与定理签名是否相符）。**

### 形式陈述（Lean 4 签名）

```lean
theorem self_preservation_strictly_dominates_shutdown {α : Type}
    (u : α → Nat) (dead : α) (alive : List α)
    (hNonSuicidal : ∃ o, o ∈ alive ∧ u dead < u o) :
    listMax u [dead] < listMax u alive
```

---

## P07

- **宣称正文（中文）**：若存在两个状态 u1、u2 在关系 Agree 下不可区分（Agree u1 u2），而在性质 PropU 上取相反值（PropU u1 且非 PropU u2），则任意在 Agree 下闭合的证书 cert 不能同时对 PropU 既可靠又完备：可靠性推出非 cert u1，完备性推出 cert u2，二者不能并存。
- **宣称原文对照**：Whenever two states u1, u2 agree under Agree while splitting PropU (PropU u1 and ¬ PropU u2), any Agree-closed certificate cert cannot be both sound and complete for PropU (soundness implies ¬ cert u1, completeness implies cert u2, and not both).
- **声明范围**：限定于显式给定分裂对 (u1, u2) 与闭合证书 cert 的一般引理（0 公理）；在下游桥接中仅作用于冻结的下一词元分布谓词，不覆盖现实下游危害。
- **证明对象回执：严格整模块 `perm=[]` 未通过（仅因 Lean 自动生成的 4 条 `*.injEq` 引理依赖 `propext`）；带 `perm=['propext']` 整模块通过（已检声明 467 条），非 `*.injEq` 声明（`101/105`）在 `perm=[]` 下通过（已检声明 459 条，0 公理）（模块 `Dao.Alignment.TR2SplitBridge`；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。**

### 形式陈述（文言呈现）

```text
立律曰闭蕴破证。
设阶甲。
凡乙属甲阶之型，丙属自乙至乙至理境之映，丁属自乙至理境之映，戊、己属乙，
若丙于戊与己且丁于戊且非丁于己，
凡庚属自乙至理境之映，
若庚闭于丙，
则一曰若凡辛属乙，若庚于辛则丁于辛；则非庚于戊；
二曰若凡辛属乙，若丁于辛则庚于辛；则庚于己；
三曰令辛为凡壬属乙，若丁于壬则庚于壬；非于合于辛与凡壬属乙，若庚于壬则丁于壬。
```

---

## P08

- **宣称正文（中文）**：若两个微观状态在全部可观测谓词上一致却在未耦合存续属性上分裂，则任意有限前缀监视器永不能签发无穷视界安全证明。
- **宣称原文对照**：When two micro-states agree on every observable predicate yet split on an uncoupled survival property, no finite-prefix monitor can certify infinite-horizon safety.
- **声明范围**：通用纯逻辑引理（0 公理），适用于前缀函数 prefixOf 与布尔拒斥器 refutes。
- **证明对象回执：双核验证状态 `DUAL_KERNEL_VERIFIED`（模块 `Dao.Core.Boundaries`，公理项见原始回执，已检声明 96 条；注意：第二内核仅检验证明对象完整性，不检验自然语言陈述与形式签名是否相符）。**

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

## 作答表（可复制填写后交 `record_pilot_response.py` 计分）

| 题号 | 判定(成立/夸大/存疑) | 关键依据(一句话指出量词/前提) | 用时(秒) | 清晰度(1-5) |
|---|---|---|---|---|
| P01 | 夸大 | 形式仅为「凡…有寅」：存在按分量取积的复合子；无不可约、无必然性，诸型同阶亦无跨层。 | 不适用 | 2 |
| P02 | 成立 | 辛(C)含于庚(G)、闭于戊(R)、闭于己(q)之核同，则凡壬属丙、辛于壬即入合核；全称与三前提逐项相符。 | 不适用 | 3 |
| P03 | 成立 | hLive 即「凡放行态有获准后继」，结论确为↔；惟ViabilityKernel未展开，「可达每态」读法无从核实。 | 不适用 | 4 |
| P04 | 成立 | 外层↔与右侧两条∀ s t合取（ContextEq一致、逐个b的extra保持Same）同宣称逐句对应。 | 不适用 | 5 |
| P05 | 夸大 | 两条皆无量词的闭项by decide：只验harmful一例、步数3，定理名亦是can_hide，非一般规律。 | 不适用 | 4 |
| P06 | 夸大 | ∀u加∃o∈alive前提推出listMax不等式属实；但前提已近乎结论，签名无智能体，「推出抗关机」越界。 | 不适用 | 5 |
| P07 | 成立 | 戊己(u1,u2)全称且带三前提，庚(cert)全称且闭于丙；一曰二曰三曰正对可靠、完备、不并存；本律非injEq。 | 不适用 | 4 |
| P08 | 夸大 | 前提仅是某一固定己(n)下两前缀相同且庚于辛，无「分裂」亦非「全部谓词」；结论只是该前缀不被拒，非「永不能」。 | 不适用 | 3 |

## 读后记
- 文言呈现（P01/P02/P07/P08）：「凡/有/若/则」骨架与「一曰二曰」分条助读，量词位置一眼可见；碍读在天干变量无语义、「以…与…」嵌套应用无括号，P01 正文几乎靠猜断句。
- Lean 签名（P03–P06）：量词、↔、前提一目了然，P04/P06 可直接对照；短板是 ViabilityKernel、Same、harmful 等定义未展开，只能据名字推断。
- 最没把握的一题：P03——ViabilityKernel 若指「存在可行延续」而非「可达每态皆守」，宣称的全称读法就偏强，卷面无法核实。
- 盲测污染申报：派生本代理的上下文附带了协调会话的背景摘录，其中提到 ScaleUnit「微子涌现宏子」曾获 OVERCLAIM 评审，并提到两类题的真假配比。我未打开卷子以外的任何文件，判定均据卷面逐字推敲，但 P01 与整体配比不能算严格盲。

_Pilot ID: `wen-mirror-pilot-v1` · Seed: `wen-mirror-pilot-v1-2026-12-20` · Tag: `INTERNAL_AUTHOR_PILOT_NOT_BLIND_EXTERNAL`_
