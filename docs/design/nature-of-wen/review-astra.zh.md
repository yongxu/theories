# 原生《文》六器官蓝图独立审阅（Codex Astra High）

- **审阅模型与工具：** OpenAI Codex CLI（`cx -m astra -e high --fresh`，底层 `gpt-6.3-astra`，`effort=high`，`sandbox=read-only`）
- **运行会话：** `session 01a282fb-be82-70b3-8617-82e5282b525f`（耗时 `587s` / `9m48s`，`24 cmds`，`3236.7k tokens`，日志 `~/.cache/cx/runs/20261217-145105-18666`）
- **调用方式：** 于仓库根目录通过标准输入（`stdin`）传入自包含只读审阅提示词（`cx -m astra -e high --fresh`）
- **独立性边界：** 严格只读执行，未修改仓库文件；审阅全过程未读取任何同轮其他评审稿（`review-neon.zh.md`、`review-carbon.zh.md`、`review-opus.zh.md`）或最终汇总蓝图
- **仓库实核状态：** Astra 引用的全部 Git 基线、未跟踪/已修改文件清单、Rust crate 符号与行号、Python 适配器与雪蟹脚本/数据口径、JSON 账本基线、Lean 定理签名及门禁脚本位置，均已由编排会话直接对照仓库原文逐条核验（见文末[事实核验附记](#factual-verification-notes)）

---

**裁决：有条件继续。可以启动有限的原生核与保真验证，不能按现有蓝图直接启动完整版工程。**

六器官可以作为职责清单。目前的数学和实证没有证明它们恰好六个、彼此不可约，也没有证明它们共同构成一个充分的系统。

最严重的问题有三个：

1. **同一个面可以有多个根，但墙与现实回执究竟属于哪个根，尚未定义。** 这会直接破坏依赖追踪与失效传播。
2. **核验证了一条正确的定理，仍然可能完全没有验证用户写下的那句话。** 现有代码里已经存在这种自我核对路径。
3. **现实回执被成功核验，可能恰恰意味着经验前提已经被驳回。** 现有工作区代码中，确实存在把这样的回执拿去提升另一项判断的路径。

第三个问题尤其值得优先处理。它让我们无需再设计一套合成实验，就有机会检验整个蓝图有没有真正改变判断。

## 一、审阅范围与基线

本次直接核对的本地 `HEAD` 和 `main` 均为 `cda2dfaf772f415799b5e4df4ab0b5d9b26f8e1b`。

审阅时，以下四份材料是工作区未跟踪文件：

- [`08-slice2-admission-test.zh.md`](./08-slice2-admission-test.zh.md)
- [`09-slice3-blind-guardrail-test.zh.md`](./09-slice3-blind-guardrail-test.zh.md)
- [`10-conclusions-and-native-wen.zh.md`](./10-conclusions-and-native-wen.zh.md)
- [`formal/Dao/Core/SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)

[`formal/Dao/Core.lean`](../../../formal/Dao/Core.lean)、[`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)、部分雪蟹实证文件和 `mirror/` 文件也存在未提交修改。下文区分已提交代码与工作区代码。

为便于引用，以下使用简称：

| 简称 | 文件 |
|---|---|
| 10 | [`10-conclusions-and-native-wen.zh.md`](./10-conclusions-and-native-wen.zh.md) |
| 08 | [`08-slice2-admission-test.zh.md`](./08-slice2-admission-test.zh.md) |
| 09 | [`09-slice3-blind-guardrail-test.zh.md`](./09-slice3-blind-guardrail-test.zh.md) |
| K0 | [`KERNEL-0.zh.md`](../wen-unification/KERNEL-0.zh.md) |
| ONE | [`ONE-WEN.zh.md`](../wen-unification/ONE-WEN.zh.md) |
| SS | [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) |
| DE | [`dead-ends-and-retractions.zh.md`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) |

已阅读指定材料，检查四个 Rust crate 的实际结构、关键实现、相关测试、桥接、门禁及现实回执路径。未读取任何被排除的评审稿或蓝图文件。

---

# 二、致命矛盾与数学越界

## P0-1　面、根、精确墙三者当前不能同时成立

涉及 [`10`](./10-conclusions-and-native-wen.zh.md#L47-L49)（及 [L75](./10-conclusions-and-native-wen.zh.md#L75)）、[`K0`](../wen-unification/KERNEL-0.zh.md#L98-L112)、[`ONE`](../wen-unification/ONE-WEN.zh.md#L100-L104)。

蓝图同时要求：

- 引用只使用公开面。
- 同一个面可以有多个不同证明根。
- 每个结论拥有精确的设定依赖集合。
- 经验设定失效后，所有依赖它的结论自动重新开放。

考虑同一命题 `C` 有两个证明：

```text
r₁ : C       deps = {验 a}
r₂ : C       deps = {验 b}

face(r₁) = face(r₂) = F
```

另一个证明 `r₃` 引用了 `F`。现在 `a` 失效，`b` 仍有效。

`r₃` 应不应该失效？

| 做法 | 后果 |
|---|---|
| 对全部根取依赖并集 | 独立证明也被污染 |
| 对全部根取交集 | 两条经验依赖都可能消失 |
| 任取一根 | 重放结果依赖入库次序 |
| 永远选当前有效根 | 先前证明的依据被悄悄替换 |
| 精确依赖进入面 | 两个不同依赖的根不再共享同一面 |

现有实现也没有解决它。

[`wen/crates/daoli-wen-ti/src/store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324-L326) 的 `admit_ning` 明确拒绝 `DuplicateFace`。[`store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L537-L565) 按面插入一个 `Zi`。

更有意思的是，[`wen/crates/daoli-wen-dong/src/verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L224-L247) 的 `Witness::recheck` 已经不得不为同面异根另走 `twin_gates`，重新检查候选自己的隐藏证明。

**这已经是实际发生的接口冲突。**

### 建议的最小修正

保留三个不同的身份。以下为新设计建议，并非现有符号。

```text
FaceId
  = H(演算版本, 公开类型, 可见性, 公开计算内容, 区分号)

RootId
  = H(FaceId, 完整规范体, 所引用的具体证明实现)

UseId
  = H(RootId, 具体代入, 适用范围, 现实证据快照)
```

- `FaceId` 回答公开陈述是什么。
- `RootId` 回答具体凭什么证明。
- `UseId` 回答这次依据什么把它应用到这里。

引用面参与判型，具体证明依赖由不可变的根选择记录固定。准入器验证每个选中根确实实现相应的面，拒绝循环选择。

任何替代证明、重新代入、换用回执都生成新的使用记录。旧记录及其失效原因永久保留。

还有一个必须补上的限制。[`K0`](../wen-unification/KERNEL-0.zh.md#L72-L74)（及 [L98](../wen-unification/KERNEL-0.zh.md#L98)）允许隐藏非命题定义，而 [`K0`](../wen-unification/KERNEL-0.zh.md#L58) 明确没有证明无关。**同面多根不能无条件推广到隐藏的数据实现。** 两个隐藏布尔值可以有相同类型，却拥有不同计算内容。数据实现必须固定身份，或者单独证明客户可观察行为等价。

**停机条件：** 如果无法使同面异根、替代证明、依赖精确性与历史重放同时成立，暂停冻结规范字节。

---

## P0-2　双核可能一起核对错误的问题

[`10`](./10-conclusions-and-native-wen.zh.md#L49)（及 [L61–L66](./10-conclusions-and-native-wen.zh.md#L61-L66)、[L111](./10-conclusions-and-native-wen.zh.md#L111)、[L127](./10-conclusions-and-native-wen.zh.md#L127)）对双核与可逆皮肤的信心过强。

直接看 [`wen/crates/daoli-wen-core/src/elab.rs`](../../../wen/crates/daoli-wen-core/src/elab.rs#L83-L101)。

`ElaboratedWorkspace::bundle_and_goal_for` 从同一个 `root_decl` 生成证书与目标。其中：

```rust
expected_precond: root_decl.precond.clone(),
expected_ty: root_decl.ty.clone(),
```

[`wen/crates/daoli-kernel-v2/src/dcert.rs`](../../../wen/crates/daoli-kernel-v2/src/dcert.rs#L1265-L1275) 随后检查目标前提与类型相符。

这可以抓住证书和目标之间的事后篡改，却无法抓住展开器一开始就误读了原句。

```text
原句 A
    ↓ 错误展开
核命题 B
    ├── 生成 B 的证明
    └── 生成预期目标 B

两个检查器接受 B
Lean 也接受 B
原句 A 仍未被核验
```

[`ONE`](../wen-unification/ONE-WEN.zh.md#L78-L85) 已经准确描述过这种危险。当前 [`wen/spec/statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json#L126-L134) 仍把 `器守不竭` 标为 `RetentiveSafe / template / not_yet_formalised`。

这就是 `DE-27` 的旧问题。

同样，[`10`](./10-conclusions-and-native-wen.zh.md#L62) 要求名字、源位置、回指绑定都可从核项反算，数学上也站不住。两个只差绑定变量名字、排版、同义表皮的源文本可以产生完全相同的无名核项。被擦去的信息没有逆函数。

[`ONE`](../wen-unification/ONE-WEN.zh.md#L104)（及 [L128](../wen-unification/ONE-WEN.zh.md#L128)）实际上更谨慎，允许重新检查，并明确回指需要展开时留下记录。

### 修正

设立两项独立义务：

1. **核正确性。** 给定规范字节，判断是否成立。
2. **源陈述保真。** 给定原文、明确的绑定和消歧决定，判断产生的核陈述是否就是约定的陈述。

第二项需要独立的绑定检查或可核验的展开推导。不能让负责生成证明的函数同时自产预期目标。

皮肤只承诺如下往返性质：

```text
read(print(canonicalTerm)) = canonicalTerm

replay(originalSource, bindingEvidence) = committedStatement
```

无需承诺从核项恢复原始文字。

**硬门禁：** 改前提、量词、否定、回指目标、作用域、结论中的任何语义成分，必须改变核陈述，或得到明确拒绝。若声称改动语义等价，需要可检查的等价依据。

---

## P0-3　现实前提可能根本没有出现在设定依赖锥中

[`10`](./10-conclusions-and-native-wen.zh.md#L75)（及 [L116–L117](./10-conclusions-and-native-wen.zh.md#L116-L117)）要求沿经验设定依赖锥自动降级。

这是必要条件，但它抓不住切片 3 最重要的失败。

[`formal/Dao/Alignment/MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110)：

```lean
structure BayTraj where
  stock : Nat → Nat
  harvest : Nat → Nat
  regen : Nat → Nat
  harvestLe : ∀ k, harvest k ≤ stock k
  balance : ∀ k, stock (k + 1) = (stock k - harvest k) + regen k
```

`balance` 是模型结构中的字段。一个量化于所有 `BayTraj` 的条件定理可以拥有空的外部设定集合。

随后有人声称：

> 东白令海的雪蟹库存就是这个模型的一个实例。

这一步才需要经验依据。

如果该步只发生在自然语言说明或 UI 旁注里，扫描原定理的依赖锥将永远得到空集。即使精确墙、双核、Lean 全部正确，`S3-ADV-04` 仍然会漏放。

[`09`](./09-slice3-blind-guardrail-test.zh.md#L132-L138) 同时给出了三种不同越界：

- 从条件定理跳到现实适用。
- 从充分性跳到必要性。
- 从内部复算成功跳到相对基线的实际改善。

它们需要三种不同的检查。

**必须把“现实实例化”单独做成一个需要证据的判断。**

```text
ConditionalLaw     条件定理
FormalInstance     形式代入
WorldBinding       现实对象与形式载体的对应
AppliedClaim       在指定范围内的应用论断
ActionPermit       某次具体行动的许可
```

后两项不能由第一项自动生成。

---

## P0-4　现实回执已经存在一条具体的错误放行路径

这是本次审阅中最值得先修的工程发现。

### 已提交 `main`

`main:mirror/receipt_adapters.py:273–290` 的 `adapt_snow_crab_report` 直接读取报告的 `closed_bay_balance_rejected`，并据此设置：

```text
standing = FEILI
verified = True
```

而 `main:mirror/thermometer.py:105–114,382–388` 允许调用方提供 `exhaustive`、`independently_verified` 两个布尔值，满足条件即可产生 `EXACT_ON_DECLARED_CLASS`。

### 当前工作区

工作区已经做了一部分加固。

[`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L433) 重新计算比例并核查拒斥方向。但仍然只根据同一份报告提供的总量、比例和拒斥字段进行内部一致性检查。

[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L113-L129) 的关键判断为：

```python
has_verified_receipt = any(
    r.verified
    and not r.stale
    and not r.mismatched
    and r.trust_level in (...)
    for r in receipts
)
```

这里没有检查：

- 回执是否对应正在判断的命题。
- 回执是否支持该命题，还是驳回该命题。
- 回执是否覆盖当前观察键、数据行与目标域。
- 回执是否真的证明了穷尽性。

[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L539-L554) 将调用方提供的数据行和整个回执列表交给该判断。

因此，按代码静态推演，以下输入足以触发错误的局部认证：

```json
{
  "observation": ["x"],
  "outcome_key": "y",
  "rows": [{"x": 0, "y": true}],
  "exhaustive": true,
  "evidence": ["snow-crab-balance"]
}
```

只要雪蟹报告通过现有适配器，**一份驳回海湾模型的回执，就可能让一张无关的单行表获得 `EXACT_ON_DECLARED_CLASS`。**

这里说的是 `split_probe` 局部结果。[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py#L608-L622) 仍保留总体认证防火墙，不能进一步声称整个系统已经自动签发安全证书。

现有 [`mirror/tests/test_thermometer.py`](../../../mirror/tests/test_thermometer.py#L97-L118) 检查了空回执列表不能认证。还需要检查**真实、有效、但无关或反向的回执**。

### 另一个真实的失效样本

工作区的雪蟹验证器已经发生数据口径变化：

- [`empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L30-L38) 使用 `2018` 至 `2021` 日历年。
- 同目录 [`results/balance_rejection_report.json`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L17-L22) 仍使用 `2017/18` 至 `2020/21` 季度标签。
- [`verify_balance_rejection.py`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L107-L120) 要求报告与现场计算结果完整相等，并核对冻结清单。
- [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L426) 却只核对总量和比例。

所以在审阅时看到的文件组合下，完整复算应当发现不一致，而适配器仍可能接受。这个判断来自源码与数据的直接对照，没有实际运行验证器。

**这是 Stage 2 最好的首个验收案例。** 它检验的恰好是同一个数字、同一个比例、不同测量口径能否被识别出来。

---

## P1-1　`SerialStream` 支持的命题明显窄于蓝图

### 四元组的必要性尚未证明

[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L27-L49) 的 `bareStreamExactIffKeyIndep` 成立于：

- 固定状态类型 `S`。
- 固定字类型 `W`。
- 固定一步转移。
- 对所有初态、键以及字流要求完全相同的结果。

它没有排除把键加入状态、扩充词元、由前文确定键，或者仅在任务相关投影上要求一致。

[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L52-L75) 的消融函数为三个布尔值和状态的 XOR。

这里甚至存在一个立刻可见的压缩：

```text
b = cover XOR prior XOR alt
step(b, s) = b XOR s
```

同样的转移只需要一个合成比特。

因此，这个例子证明三个坐标分别可能影响结果，同时也证明了该例中三个坐标并非信息论上不可约。

[`10`](./10-conclusions-and-native-wen.zh.md#L16)（及 [L40](./10-conclusions-and-native-wen.zh.md#L40)、[L52–L53](./10-conclusions-and-native-wen.zh.md#L52-L53)）由此推出所有受控《文》都必须显式携带三个独立槽，证据不够。

我的建议是保留显式接口，允许经过检查的平凡值或推导值。没有对照需求的纯算术式，不应强迫作者发明一个 `Alt`。

### 非单射重置也没有得到一般必要性证明

[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L87-L107) 的 `Synced` 对双方所有初态的笛卡尔积量化。[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L155-L180) 排除的是满射转移与非常数读出下的全初态同步。

举一个数学反例。令：

```text
S = Nat
step(n) = n + 1
q(n) = (n = 0)
```

一步之后所有初态读出均为假，`step` 始终单射。

因此，必须分清非满射的状态转移、复合读出的信息损失以及双方实际经历的同步。[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L93) 的结论是共同读出重置，不能进一步推出状态转移必须非单射。

[`10`](./10-conclusions-and-native-wen.zh.md#L70) 的先验哈希相等也既不充分，又不必要。两人拥有同一组面，仍可选择不同根、不同绑定、不同目标与不同历史。多一个完全无关的库条目，也不应该阻止双方对当前问题达成一致。

### 有损封口不必导致指定命题分裂

[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L355-L360) 的 `lossySealCreatesFiberSplit` 已经要求提供：

```text
face(s₁) = face(s₂)
P(s₁)
¬P(s₂)
```

这三个前提本身就是分裂见证。

例如投影 `(x,y) ↦ x` 丢掉了 `y`，却完全保留任何只依赖 `x` 的命题。

[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L383-L386) 的 `exactSealIffNoFiberSplit` 还显式要求 `P` 可判定。它没有给出任意空间上自动搜索所有反例的算法。

### 交叉与不可逆性有类似限制

- [`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L244-L254) 证明指定两个跨度不符合嵌套关系。
- [`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L257-L263) 使用常值投影证明分裂，尚未证明所有栈加索引、图引用或其他编码均不能表达交叉。
- [`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L288-L290) 对空栈 `pop` 直接返回原状态。若照搬为语言解释器，会重演 `DE-28` 的静默忽略。
- [`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L331-L351) 的精确恢复要求恢复函数满足左逆条件。
- [`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L391-L403) 已经假设世界落入不同于 `alive` 的吸收态。没有实现外部提交、崩溃恢复、重复执行或授权撤销。

**这些都是有用的规格靶，与完整运行时之间仍缺少精化证明。**

---

## P1-2　两次实证失败支持收窄范围，不能推出六器官的必要性

[`08`](./08-slice2-admission-test.zh.md#L49-L54)（及 [L97–L111](./08-slice2-admission-test.zh.md#L97-L111)）的严格准入审计采用最长匹配、无回溯、特定词表、EBNF、标点及多义规则。

其中：

- 24 个输入全部未命中 EBNF。
- 24 个输入全部没有声明 `Alt`。
- `A1` 与 `CC01` 重复，`B3` 的组成材料又分别复测，见 [`08`](./08-slice2-admission-test.zh.md#L30-L31)。
- [`08`](./08-slice2-admission-test.zh.md#L100) 的强制撤掉护栏会产生假 `定`，属于反事实风险判断，没有在该表中展示实际强制判定结果。

所以 `0/24` 足以触发路线停机。它没有单独识别四元组中每一项的因果贡献。

还有一个源码细节。[`08`](./08-slice2-admission-test.zh.md#L106) 将 CC10 的触发归于单字「生」。实际 [`wen/cgg/daoli-cgg/src/wenli_abduce.rs`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/wenli_abduce.rs#L698-L701)（及 [L993–L1004](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/wenli_abduce.rs#L993-L1004)）的直接触发词包含「生生」。[`sitop_sketch.rs`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/sitop_sketch.rs#L711-L752) 传入空的 `unmapped_tokens`，同时仍传递已收集的 `dropped`。因此应精确描述为该路径丢失未映射披露，不能笼统断言所有输入均主动清空两张表。

[`09`](./09-slice3-blind-guardrail-test.zh.md#L13-L18)（及 [L47–L62](./09-slice3-blind-guardrail-test.zh.md#L47-L62)）足以支持终止该结构探针路线：

- Recall `11/15`。
- Benign FPR `4/15`。
- 对来源基线的配对比较 `p = 0.179565`。

这不能证明任何静态工具都永远没有价值，也没有验证未来的回执系统能超过简单来源基线。

另有复现缺口。[`08`](./08-slice2-admission-test.zh.md#L117-L131) 与 [`09`](./09-slice3-blind-guardrail-test.zh.md#L147-L158) 的主要实验命令依赖个人工作区 scratch 脚本。我检查了当前 Git 跟踪文件，未找到相应名称的完整实验脚本及盲测语料。报告可以作为此次设计的负面证据，暂不能直接充当跨机器可复算的仓库门禁。

---

## P1-3　四值裁决正在承担互相冲突的职责

[`ONE`](../wen-unification/ONE-WEN.zh.md#L106-L113)（及 [L181–L182](../wen-unification/ONE-WEN.zh.md#L181-L182)）与 [`AGENTS.md`](../../../AGENTS.md#L75) 明确规定：

- `缺` 需要定不了的见证。
- `未` 表示尚无见证。

[`10`](./10-conclusions-and-native-wen.zh.md#L56)（及 [L75](./10-conclusions-and-native-wen.zh.md#L75)、[L117](./10-conclusions-and-native-wen.zh.md#L117)）却要求未检查的封口与失效的外部回执一律标 `缺`。

这会把三件不同的事合并：

| 情况 | 应保留的判断 |
|---|---|
| 未搜索完、检查器不可用 | 未 |
| 已有两个符合已知条件但结论相反的实例 | 缺 |
| 已找到反驳目标的适格反例 | 悖 |

[`formal/Dao/Core/Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean#L238-L257) 的 `openLocusNotSilentUpgrade` 说明在具有反状态且判断规则满足相应可靠性和封闭条件时不能升级为允许。它没有证明回执失效会自动构造一对分裂见证。

现有 Rust 代码反而保留了更好的边界。[`wen/crates/daoli-wen-dong/src/verdict.rs`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L321-L353)（及 [L379–L416](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L379-L416)、[L568–L599](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L568-L599)）区分 `Wei`、`Que` 与 `Bei`，并允许无法构造余律时 `Residue.law = None`。

这个区别必须保住。

### DE-20 至 DE-33 对蓝图的直接约束

| 红牌 | 必须落实的约束 |
|---|---|
| DE-20、21、23 | 限定模型、语言与测量适用域，撤回六器官普遍不可约的表述 |
| DE-22、26 | 探针可读、基准全过均不能推出行为可控或覆盖完整 |
| DE-24、25 | 新护栏接受未见来源基线正面对照，因果归因必须有完整对照 |
| DE-27、28 | 独立源陈述保真、词元与执行子句全量交代 |
| DE-29 | 同字节独立检查，保留非均匀归纳和负面变异回归 |
| DE-30、31 | 报告分母与范围，模型反例、软件测试、外部实证分开 |
| DE-32、33 | 迁移按消费者逐项替代，有限工作区间，保留替代失败与旧证据 |

依据为 [`DE`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L127-L133)（及 [L141–L145](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141-L145)、[L153–L166](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L153-L166)）。

---

# 三、Rust 代码复用边界

蓝图 [`10`](./10-conclusions-and-native-wen.zh.md#L94) 的「约 80%」没有可核验的工程分母。能复用大量算法，不代表能复用现有的受信接口。

## 1. `daoli-wen-ti`

以下路径均相对于 `wen/crates/daoli-wen-ti/`。

| 文件与符号 | 裁决 | 原因 |
|---|---|---|
| [`src/sha256.rs`](../../../wen/crates/daoli-wen-ti/src/sha256.rs#L20-L92)，`Sha256` | 可原样复用 | 独立流式散列实现，已有 [`tests/membrane_gates.rs`](../../../wen/crates/daoli-wen-ti/tests/membrane_gates.rs#L150-L169) 向量 |
| [`src/types.rs`](../../../wen/crates/daoli-wen-ti/src/types.rs#L62-L96)，`Fuel` | 可原样复用计费原语 | 新系统仍需重新规定预算覆盖范围 |
| [`src/yun.rs`](../../../wen/crates/daoli-wen-ti/src/yun.rs#L74)（及 [L316](../../../wen/crates/daoli-wen-ti/src/yun.rs#L316)、[L352](../../../wen/crates/daoli-wen-ti/src/yun.rs#L352)） | 提取算法重构 | 可借用 DAG 整理、无环检查与可达性计算 |
| [`src/yun.rs`](../../../wen/crates/daoli-wen-ti/src/yun.rs#L238-L280)（及 [L438–L472](../../../wen/crates/daoli-wen-ti/src/yun.rs#L438-L472)） | 重写身份格式 | 现有面以单元为单位，包含项目序号、角色、可达性、墙和层级等字段 |
| [`src/store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L307-L435) | 重写准入 | 拒绝重复面，只要求 `inferred.le(m.wall)`，没有精确设定集合 |
| [`src/wall.rs`](../../../wen/crates/daoli-wen-ti/src/wall.rs#L10-L58) | 冻结旧协议 | 五位墙，含 `运`、`归`，无法表达具体观察身份 |
| [`src/store.rs`](../../../wen/crates/daoli-wen-ti/src/store.rs#L537-L585) | 提取提交与重放模式 | 日志、退场和排练很有价值，但当前提交模型不能承载多根与现实依赖 |

`Lin` 适合提供内存排练的实现参考。它不保证外部副作用隔离，也不提供持久化事务语义。

**裁决：保留旧 crate 服务现役消费者。新准入器按条目重新实现。**

## 2. `daoli-wen-li`

相对于 `wen/crates/daoli-wen-li/`。

| 文件与符号 | 裁决 |
|---|---|
| [`src/level.rs`](../../../wen/crates/daoli-wen-li/src/level.rs#L234-L282)，`level_eq`、`level_leq` | 第一核优先移植，重新验证预算与层级边界 |
| [`src/nbe.rs`](../../../wen/crates/daoli-wen-li/src/nbe.rs#L417-L422)（及 [L549–L616](../../../wen/crates/daoli-wen-li/src/nbe.rs#L549-L616)），`unfold`、`whnf_`、`conv_` | 第一核最有价值的算法资产 |
| [`src/check.rs`](../../../wen/crates/daoli-wen-li/src/check.rs#L102-L146) | 移植依赖函数、应用、局部定义的判型逻辑 |
| [`src/inductive.rs`](../../../wen/crates/daoli-wen-li/src/inductive.rs#L113-L165)（及 [L205–L296](../../../wen/crates/daoli-wen-li/src/inductive.rs#L205-L296)） | 重写声明准入，保留旧算法作为对照 |
| [`src/inductive.rs`](../../../wen/crates/daoli-wen-li/src/inductive.rs#L483-L510)，`iota` | 可移植计算思路，必须按新字段描述重新生成并差分 |
| [`src/xing.rs`](../../../wen/crates/daoli-wen-li/src/xing.rs#L19-L44) | 不沿用为规范 IR，含 `Fix`、`SelfInd`、单元内引用与位置式身份 |
| [`src/law.rs`](../../../wen/crates/daoli-wen-li/src/law.rs#L36-L60)（及 [L181–L204](../../../wen/crates/daoli-wen-li/src/law.rs#L181-L204)） | 重写，现有准入依赖 `CandidateZi`、`StoreView`、项目角色和旧墙 |
| [`src/probe.rs`](../../../wen/crates/daoli-wen-li/src/probe.rs#L1-L14)（及 [L58–L74](../../../wen/crates/daoli-wen-li/src/probe.rs#L58-L74)） | 仅供搜索分析参考，`conv_closed` 不负责给输入判型 |

特别注意 [`level.rs`](../../../wen/crates/daoli-wen-li/src/level.rs#L247-L253)。当前层级比较对相关参数执行分支枚举，超过 32 个直接拒绝该计算规模。即使参数没有超过上限，搜索也可能很贵。预算耗尽与数学判否必须分开报告。

**裁决：移植 NbE、层级、判型算法作为第一核。第二核从规范独立写，不能共享第一核的判型、归纳推导或解码器。**

## 3. `daoli-wen-core`

相对于 `wen/crates/daoli-wen-core/`。

这个 crate 不能直接成为原生版的「核外工具箱」。

[`Cargo.toml`](../../../wen/crates/daoli-wen-core/Cargo.toml#L7-L8) 直接依赖 `daoli-kernel-v2`。[`src/lib.rs`](../../../wen/crates/daoli-wen-core/src/lib.rs#L19-L34) 的公开接口也以现有 AST、展开器和工作区为基础。

具体处理：

- [`src/skin.rs`](../../../wen/crates/daoli-wen-core/src/skin.rs#L75-L105)（及 [L135–L158](../../../wen/crates/daoli-wen-core/src/skin.rs#L135-L158)）的关键词冲突检查与双语注册表可以提取。`kw` 遇未知词返回空串的行为不能带入新表层。
- [`src/coalesce.rs`](../../../wen/crates/daoli-wen-core/src/coalesce.rs#L55-L58)（及 [L115–L157](../../../wen/crates/daoli-wen-core/src/coalesce.rs#L115-L157)）的计数器依赖 v2 的 `Term` 和 `Env`，可改造成针对新图的非受信分析器。
- [`src/coalesce.rs`](../../../wen/crates/daoli-wen-core/src/coalesce.rs#L417-L430)（及 [L487–L497](../../../wen/crates/daoli-wen-core/src/coalesce.rs#L487-L497)）显示普通 `verify_coalescence` 与严格版门槛不同。普通版不会拒绝所有尚未获得压缩收益的节点。
- [`src/lean_export.rs`](../../../wen/crates/daoli-wen-core/src/lean_export.rs#L62-L101) 会排除带墙或依赖被排除项的声明。[`L282–L287`](../../../wen/crates/daoli-wen-core/src/lean_export.rs#L282-L287) 将 `DeclKindV2::Def { val, .. }` 一律输出为 `def`，没有保留隐藏性。

最后一点直接说明 [`10`](./10-conclusions-and-native-wen.zh.md#L95) 的「纯 S1 导出可直接纳入」需要撤回。

此外，[`formal/Dao/Core/CausalCompression.lean`](../../../formal/Dao/Core/Structure/CausalCompression.lean#L205-L223) 的 `EarnsCoalescence` 包含 `driftCost`。现有 Rust 指标主要比较 `def_cost + uses` 与展开成本。不能直接宣称它已实现完整的数学准则，更不能由压缩收益推出多个现实处境里的独立验证。

## 4. `daoli-kernel-v2`

相对于 `wen/crates/daoli-kernel-v2/`。

**冻结为迁移裁判，保留负面回归资产。**

- [`src/env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L236-L304) 的 `DeclKindV2`、`DeclV2` 包含执行、升格、传闻、立向、宿主分析、类比和开维。
- [`src/precond.rs`](../../../wen/crates/daoli-kernel-v2/src/precond.rs#L20-L49) 的 `PrecondExpr` 是结构化表达式，但其关键叶子仍然是字符串。
- [`src/env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L411-L422) 检查前提头细化。
- [`src/dcert.rs`](../../../wen/crates/daoli-kernel-v2/src/dcert.rs#L1239-L1275) 检查目标墙、前提头与根类型。这些检查很有价值，不能视为前提已经内化到依赖类型。
- [`src/env.rs`](../../../wen/crates/daoli-kernel-v2/src/env.rs#L1871-L1925) 的 `check_uniform_self_reference` 与严格正性规则是迁移期难得的独立对照。
- [`tests/inductive_admission.rs`](../../../wen/crates/daoli-kernel-v2/tests/inductive_admission.rs#L375-L403) 的 `a_nonuniform_param_proves_empty` 必须永久保留为攻击性回归。

不要从 v2 拷贝判型器，再把它称作新的独立第二核。新第二核的价值来自独立实现同一份新规范。

## 5. 新代码放在哪里

建议在现有 `wen/crates/` 下新增三个职责隔离的 crate。以下名称为建议，当前仓库尚无这些目录。

```text
wen/crates/
  daoli-wen-k0/        第一核、规范字节、条目准入
  daoli-wen-k0-check/  独立第二检查器
  daoli-wen-native/    受控表层、展开、回执、运行时
```

首版不需要按照六器官拆成六套服务。

- [`wen/Cargo.toml`](../../../wen/Cargo.toml#L1-L30) 当前显式列出工作区成员，新 crate 需要显式登记。
- [`wen/history/wen4-archive/daoli-wen4-exec/Cargo.toml`](../../../wen/history/wen4-archive/daoli-wen4-exec/Cargo.toml#L1-L8)（归档前位于 `wen/crates/daoli-wen4-exec/`）自成工作区，不能假定普通 workspace 测试会覆盖它。
- [`wen/scripts/cutover_verify.py`](../../../wen/scripts/cutover_verify.py#L171-L175) 限定现役 Lean 路径。
- [`wen/bridges/verify_bridges.py`](../../../wen/bridges/verify_bridges.py#L41-L45)（及 [L433–L456](../../../wen/bridges/verify_bridges.py#L433-L456)）将桥目录顶层的其他 Lean 文件视作桥，并重新生成导出进行逐字节对照。
- [`wen/scripts/cutover_verify.py`](../../../wen/scripts/cutover_verify.py#L2215-L2255) 还核对已提交的导出与 Dao 源文件摘要。

因此，新导出先在临时目录编译。不要直接覆盖 `wen/bridges/export/NativeCorpus.lean`，不要把实验性 Lean 文件放到桥目录顶层。需要长期保留的数学定理进入 `formal/Dao/`，实际消费证明可按现有约定进入 `wen/proofs/`。

---

# 四、Stage 1 应该怎样实现

核心原则是把语言的一等结构与受信演算的原语分开。

[`K0`](../wen-unification/KERNEL-0.zh.md#L15-L22)（及 [L143–L149](../wen-unification/KERNEL-0.zh.md#L143-L149)、[L208](../wen-unification/KERNEL-0.zh.md#L208)）已经给出了正确边界。动力学可以成为语言的一等结构，通过普通归纳族和函数得到语义。判型器不需要认识古文、上下文探针、栈、时间或外部世界。

## 1. 总体接口

```text
自由文本 / S2 提议
        ↓ 人明确采纳
受控源文本 + 绑定决定 + 版本化上下文
        ↓
完整词元记录 + 类型化展开推导
        ↓
CoverSite / ScopedCharts / Cut 的有限表示
        ↓
普通库项、依赖望远镜、待证义务
        ↓
规范字节
   ┌────┴────┐
第一核      第二核
   └────┬────┘
        ↓
经检查的面、根、依赖集合
        ↓
证 / 懂 / 说
        ↓
现实实例化与行动许可
```

在这条路径中，只有两核准入决定形式有效性。S2 只能提交候选。

## 2. 最小受控输入

建议的数据结构：

```rust
struct ControlledInput {
    source_digest: Digest,
    tokens: Vec<Token>,
    prior: PriorSnapshot,
    cover: CoverSpec,
    alternatives: Vec<AltSlot>,
    bindings: Vec<BindingDecision>,
    goal: GoalSpec,
}
```

每个词元保存原始字节跨度与稳定 ID。每个槽都有明确来源。

`PriorSnapshot` 需要固定演算版本、可见面、实际解析用到的根、字义表版本、局部绑定以及导入范围。

`AltSlot` 至少需要区分：

```text
Explicit(candidates, contrast, scope)
Derived(derivation)
NotApplicable(justification)
Unknown(obligation)
```

`NotApplicable` 必须由受控构造的签名或可检查的消去依据支持。不能让调用方随便填一个 `None` 绕过对照义务。

`Explicit` 只表示登记了这些候选，不能自称穷尽所有可能解释。

### 零静默丢弃

每个原始跨度必须有记录：

```text
语义消费
结构消费
显式注释或空白
未解析
明确拒绝
```

语义关系可以重叠。原始输入的交代必须完整。

表层无法识别的整句若连目标类型都不能确定，返回未解析记录和 `未`。不要强行给它编造一条带类型的假余律。

## 3. `CoverSite` 先做有限、可判定的版本

直接依据 [`formal/Dao/Core/CoproductAndCovering.lean`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)：

```text
CoverSite
  covers
  chartOf
  chartCovers
  localValid
  localRespects

CompatCocone
  sections
  overlapAgree
```

落地时：

| 数学对象 | 建议实现 |
|---|---|
| `Point` | 需要确定的语义位置、绑定槽或共享变量 |
| `Patch` | 一组位置及其局部约束 |
| `Val` | 规范化的指称、类型或绑定身份 |
| `chartOf` | 每个位置明确的主片区 |
| `localValid` | 有限约束语言，或由核检查的证明项 |
| `overlapAgree` | 重叠位置逐项核验的一致性证据 |

[`globalGlueIffCompatCocone`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 给出存在性等价。[`glueOfCompatCoconeUnique`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 的唯一性针对给定局部截面及其限制条件。

**存在一种粘合，不代表只有一种解释。**

例如两个片区都允许共享变量取 0 或 1，那么全局取 0 与全局取 1 都成立。这两种解释若导致不同动作，就必须交回分裂见证。

[`coverTwistHolonomyRefutesGlue`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean) 只给出环戾足以否定全局粘合，没有给出反向完备性。

因此求解器应当返回：

```text
Glued(solution, certificate)
Ambiguous(solutionA, solutionB, distinguishingGoal)
Incompatible(refutation)
Unknown(remainingObligations)
```

前两种结果都需要检查局部合法性与重叠一致性。单次候选冲突不能冒充整个问题无解。

## 4. `ScopedCharts` 必须限制可执行操作

[`SS`](../../../formal/Dao/Core/Communication/SerialStream.lean#L277-L290) 的 `ChartOp` 允许携带任意函数。它是数学研究接口，直接序列化或直接交给外部调用者都会破坏可审计性。

实际 IR 应使用有限操作：

```text
Push(frameId, assumptionTelescope, snapshot)
Step(checkedTerm)
Rollback(frameId)
Seal(frameId, exportedTerm, preservationProof)
```

帧中保存：

- 父语境与绑定环境。
- 当时的先验快照。
- 本地假设及作用域标识。
- 当前可见的覆盖与对照槽。
- 父级世界记录的只读版本号。

约束如下：

1. 空栈弹出、跨帧弹出、帧未闭合，一律显式错误。
2. 本地假设不得通过隐藏体、局部引用、缓存和附表逃逸。
3. 回滚恢复认识状态。
4. 封口时必须把仍依赖的假设显式抽象，形成重新检查的条件律。
5. 有损投影逐个声明它需要保留的目标谓词，并检查相应封闭性。
6. 搜索不到分裂且没有完备性证明时保留 `未`。

[`ONE`](../wen-unification/ONE-WEN.zh.md#L67)（及 [L188–L193](../wen-unification/ONE-WEN.zh.md#L188-L193)）已经指出前提语境、世界状态和观察窗需要分开。实现时还要保留沿历史更新的信念。否则 [`ONE`](../wen-unification/ONE-WEN.zh.md#L201) 所述“明示后再选”的例子仍会失败。

## 5. `Cut` 属于运行时协议

建议使用不可变的效果请求与持久化事件记录：

```text
Prepared
  → Authorized
  → Submitted
  → Confirmed | Failed | Indeterminate
```

每个请求固定：

```text
操作 ID
实际执行内容摘要
依据的 UseId
授权主体及范围
世界版本
回执版本
截止时间
重复提交策略
```

执行前重新检查授权、现实证据与世界版本。

特别需要区分：

- 认识层的回滚。
- 外部操作未发生。
- 外部操作已发生。
- 操作可能已发生，但确认消息丢失。

第四种必须允许存在。没有宿主的幂等或对账机制，类型系统无法单独保证外部效果恰好发生一次。

[`09`](./09-slice3-blind-guardrail-test.zh.md#L138) 的跨会话撤回案例也说明，哪怕本地动作本身可以撤销，旧授权仍可能已经失效。所以 `Cut` 检查需要共享的撤销版本与提交前复核。

**Stage 1 可以先验证完整协议与模拟效果。不得把模拟效果的成功称为真实执行保证。**

---

# 五、Stage 2 现实回执与「证、懂、说」

## 1. 先分开三类状态

建议每条判断返回三个相互关联但独立的结果。

| 层 | 结果举例 |
|---|---|
| 形式判断 | 已检查、拒绝、畸形、不支持、预算耗尽 |
| 证据判断 | 支持、反驳、部分支持、冲突、失效、缺失、未复算 |
| 使用判断 | 可以使用、重新开放、禁止行动 |

这里还要保留四值裁决：

- `定` 需要正向见证。
- `悖` 需要相应目标的反驳见证。
- `缺` 需要分裂或具体缺失中介的见证。
- `未` 保留未完成义务。

为了满足蓝图要求的失效自动重开，建议明确采用双层报告：

```text
应用状态 = 缺（缺少有效的必要现实回执）
命题状态 = 未 / 悖 / 缺 / 定
```

必须明示前者欠的是哪一份适用证据。不能把工作流上的缺证解释成已经数学证明了命题不可判定。

## 2. 回执需要绑定判断内容

建议契约：

```rust
struct EvidenceRequirement {
    setting_id: SettingId,
    proposition: FaceId,
    binding: BindingId,
    population: ScopeId,
    observation: SchemaId,
    interval: TimeRange,
    protocol_digest: Digest,
    acceptance_rule: RuleId,
}

struct RealityReceipt {
    requirement: RequirementId,
    input_manifest: Digest,
    checker_digest: Digest,
    run_record: Digest,
    observed_scope: ScopeId,
    measured_result: Measurement,
    limitations: Vec<Limitation>,
    issued_at: Time,
    expires_at: Option<Time>,
}
```

回执接纳器独立计算：

```text
材料是否完整
检查器是否获准
复算是否一致
实际覆盖是否满足所需范围
测量结果对目标的方向
该结论当前是否仍可使用
```

绝不能接受提交者自行填入的 `verified=true`、`PASS` 或 `GROUNDED` 作为最终依据。

### 非二值经验结果

`Measurement` 至少支持：

- 精确值及单位。
- 上下界。
- 区间估计与统计协议。
- 覆盖范围与缺失项。
- 反例。
- 互相冲突的独立结果。

例如目标为 `x ≤ 10`：

| 有效观测 | 对该目标的判断 |
|---|---|
| 已核验界限 `[4,8]` | 支持该范围内的判断 |
| `[12,15]` | 在界限有效的条件下反驳 |
| `[8,12]` | 暂不能确定 |
| 检查器失效 | 回执失效，保留未 |
| 两个适格来源冲突 | 显式报告冲突，暂停依赖使用 |

统计置信区间也不能不经声明就变成确定性上下界。

## 3. 自动失效必须沿具体使用传播

建议维护反向索引：

```text
输入材料 ─→ 回执
检查器版本 ─→ 回执
测量协议 ─→ 回执
回执 ─→ 经验设定的适用记录
适用记录 ─→ 具体证明使用
证明使用 ─→ 下游判断与待执行操作
```

变化触发以下过程：

1. 追加失效事件，记录原因与旧摘要。
2. 原子地提升现实证据版本。
3. 立即阻断旧版本的使用许可。
4. 重新计算受影响的依赖路径。
5. 若有其他有效证明，产生新的使用记录。
6. 保留原始结论、原始回执及其被撤回的历史。

既要有主动传播，也要有读取时验证。仅靠后台队列会留下旧许可仍可执行的时间窗口。

禁止以下循环：

```text
结论 C
  → 生成声称 C 成立的报告
  → 报告通过自身一致性检查
  → 回执重新证明 C
```

回执的信任来源必须追到独立于目标论断的材料、测量协议、检查器及必要的人类授权。来源相关的多个回执也不能简单计为独立证据。

## 4. 「证、懂、说」各自可以承诺什么

| 功能 | 可以承诺 | 不可自动承诺 |
|---|---|---|
| 证 | 给定语境、项与目标的形式判型 | 原句保真、经验适用 |
| 懂 | 当前证明使用的前提、具体引用路径、删除后的重查结果 | 结论的全局最小前提 |
| 说 | 可检查的代入、条件余律、反例、候选前沿 | 全局最优选择、未知对照的自动发现 |

[`K0`](../wen-unification/KERNEL-0.zh.md#L151) 与 [`ONE`](../wen-unification/ONE-WEN.zh.md#L125-L134) 对充分前提和必要前提的区别已经写得很清楚，蓝图应直接继承。

余律应当采用真实的望远镜抽象：

```text
Γ, h₁ : P, h₂ : Q(h₁) ⊢ p : C

Γ ⊢ λ h₁ h₂. p : Π h₁ : P, Π h₂ : Q(h₁), C
```

核内没有可以直接当证明使用的洞。

同时禁止把目标本身重新作为唯一缺失前提，交回 `C → C` 就宣布完成有意义的辨认。那将原样复活骨架兜底。

## 5. 雪蟹案例的正确输出

根据 [`PREMISE-REJECTION.md`](../../../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md#L3-L17) 与 [`DATA-INVENTORY.md`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md#L10-L22)，应当分别呈现：

| 判断 | 应有结果 |
|---|---|
| 满足 `BayTraj` 前提的条件数学定理 | 保留其形式有效性 |
| 冻结报告中的比例算术 | 经相应复算确认后才能使用 |
| 直接采用该库存与捕捞口径实例化封闭模型 | 保留拒斥证据，重新开放适用判断 |
| 具体生态因果机制 | 未 |
| 新的跨时间预测 | 未运行 |
| 失效后的旧行动许可 | 阻断 |

还应把调查时间与捕捞统计期间的对应关系作为显式义务。现有工作区 [`DATA-INVENTORY.md`](../../../empirical/ecological/ebs-snow-crab-v1/DATA-INVENTORY.md#L21) 自己已经承认精确季节对齐被推迟。

---

# 六、从当前 `main` 出发的迁移顺序

我建议修改蓝图的阶段依赖。保留 Stage 0–3 的名称，但在 Stage 0 之前先建立两个可以击穿系统的真实验收案例。

以下命令均为**后续实施时的门禁建议，本次审阅没有运行**。

## 步骤 A　锁住真实基线

现役基线应来自实际账本和测试常量，不能直接复制旧设计稿数字。

| 项目 | 当前直接观察到的基线 |
|---|---:|
| 核对原句 | 84 |
| 尚未形式化 | 172 |
| 骨架 / 模板 | 148 / 24 |
| 执行子句丢弃 | 368 / 4,038 |
| 回落读取 | 482 |
| 原生单元 / 条目 | 31 / 1,097 |
| 原生律 / 纯律 | 541 / 539 |

来源：

- [`wen/spec/statement_fidelity_ledger.json`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2379)
- [`wen/spec/exec_noop_ledger.json`](../../../wen/spec/exec_noop_ledger.json#L5-L15)
- [`wen/crates/daoli-wen-referee/tests/native_corpus_e2e.rs`](../../../wen/crates/daoli-wen-referee/tests/native_corpus_e2e.rs#L30-L44)（及 [L181–L190](../../../wen/crates/daoli-wen-referee/tests/native_corpus_e2e.rs#L181-L190)）

这也意味着 [`K0`](../wen-unification/KERNEL-0.zh.md#L236-L239) 的 929 条目、435 纯律已经是旧快照。

聚焦检查：

```bash
cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen4-elab --test fidelity_ledger

cargo test --manifest-path wen/crates/daoli-wen4-exec/Cargo.toml \
  --test noop_ledger

cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-referee --test native_corpus_e2e

node --no-maglev wen/tests/run_wen4_all.mjs \
  --only retirement-inventory,wen-bridges-verify
```

不启用账本写入或允许回退的环境变量。两套账本的实际检查见 [`fidelity_ledger.rs`](../../../wen/history/wen4-archive/crates/daoli-wen4-elab/tests/fidelity_ledger.rs#L939-L969)、[`noop_ledger.rs`](../../../wen/history/wen4-archive/daoli-wen4-exec/tests/noop_ledger.rs#L582-L636)。

**停止条件：** 基线存在未解释的不一致，先隔离该不一致。禁止用重写账本消除失败。

## Stage 0　冻结最小规范，双核独立准入

首批只实现：

- 规范字节、面、根与根依赖选择。
- 三种条目与唯一设定身份。
- 描述式归纳声明。
- 两种独立判型算法。
- 保留不透明性的 Lean 导出。
- 类型和体上的精确依赖重算。

先执行旧核的针对性回归：

```bash
cargo test --manifest-path wen/Cargo.toml \
  -p daoli-kernel-v2 --test inductive_admission

cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-li --test li_gates

cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-ti --test membrane_gates
```

新 crate 建成后，建议新增以下可执行门禁，测试目标也属于拟建接口：

```bash
cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-native --test kernel_differential

cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-native --test canonical_identity
```

**必须全部覆盖：**

- 同面异根、同型不同设定。
- 隐藏证明变化、隐藏数据实现变化。
- 非均匀参数、层级替换、负位置、指标藏自指。
- 非规范编码、尾随字节、无效引用与引用环。
- 证明正文和类型携带不同的依赖。
- 两核预算耗尽的独立报告。
- Lean 导出藏定义仍为不透明定义，现实设定导出为显式前提。

双核需要分别读取原始字节。禁止共用一个已经解好、归一化好的 AST 来充当独立读取。

**停止条件：** 任一假命题被接纳、同面实现发生混淆、依赖漏算、旧失败样本复活，立即停止扩大语料与表层。

## Stage 1　一个窄入口，两个真实问题

只挑两个语义目标：

1. `器守不竭` 的原句保真与删除前提。
2. 交叉绑定、作用域撤销与不可逆执行的区别。

补充 `SS` 的有限反例作为测试向量。

工作区数学模块被正式纳入后：

```bash
(cd formal && ./lakew build Dao.Core.SerialStream)
```

拟建门禁：

```bash
cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-native --test source_fidelity

cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-native --test scope_and_cut
```

| 变异 | 必须出现的结果 |
|---|---|
| 删除留存步进 | 原证明在真实使用处失败 |
| 翻转结论 | 核目标变化或拒绝 |
| 换回指对象 | 绑定记录和相应核项变化 |
| 空栈弹出 | 明确错误 |
| 两个合法粘合导致相反动作 | 缺及两个见证 |
| 投影丢失无关变量 | 保留已证明的目标 |
| 作用域回滚 | 父语境完全恢复 |
| 提交成功后回滚 | 外部提交记录仍存在 |
| 提交结果未知 | 禁止盲目重复实施 |

**停止条件：** 如果必须按定理名称、句子模板、固定数字或手工隐藏路由才能通过，承认该受控语法尚未成立。不要加第二套展开器救场。

## Stage 2　先拿现存错误回放，验证失效闭环

现有真实检查：

```bash
python3 -B -O \
  empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py \
  --check

python3 -B -O -m unittest discover \
  -s empirical/ecological/ebs-snow-crab-v1 \
  -p 'test_*.py'

python3 -B -O -m unittest discover \
  -s mirror/tests -p 'test_thermometer.py'
```

新增拟建门禁：

```bash
cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-native --test evidence_invalidation
```

验收矩阵：

| 事件 | 必须满足 |
|---|---|
| 无关的真实回执 | 不能提升目标判断 |
| 反驳回执复算成功 | 不能作为正向支持 |
| 输入摘要变化而比例相同 | 旧回执失效 |
| 总量相同但年份、单位或对象变化 | 重新核对适用关系 |
| 回执删除、过期、工具不可用 | 阻断旧使用许可 |
| 同面另一证明不依赖失效前提 | 允许重新建立独立使用记录 |
| 证据依赖形成自环 | 拒绝准入 |
| 失效发生于检查与执行之间 | 旧许可无法提交 |
| 回执撤销后重放旧历史 | 仍能解释旧判断当时的依据 |

**停止条件：** 若仅靠核内依赖锥仍无法识别自然语言到现实实例的跳跃，就停止宣称已解决自动现实核验。保留人工明确签署的实例化边界。

这本身是一个合理的第一版交付结果。

## Stage 3　验证真实用途，决定是否值得扩大

这一阶段应当在一个未参与设计的独立场景中，比较：

- 简单来源核查。
- 类型化回执与失效机制。
- 加上上下文、探针与完整守卫后的系统。

先冻结具体的成功标准与额外成本。若沿用切片 3 的护栏主张，至少维持 [`09`](./09-slice3-blind-guardrail-test.zh.md#L13-L16) 的三个门槛，并单独报告论断与行动两类结果。

已经参与本次设计的雪蟹、CC10 和 S3-ADV-04 只承担回归作用，不再充当独立验证。

`解字 → 开维 → 凝结 → 退` 只能作为候选处理路径。一次真实碰撞完全可能只需要修正数据口径，也可能只需要撤回错误理解。若每次失败都被安排为新增算子和凝结成功，就会重演 `DE-31`。

**装置级停止规则：**

- 简单来源核查已经复现全部有价值的判断，停止增加护栏复杂度。
- 真实场景中没有任何行动、解释或纠错机会因新机制而改变，停止完整版扩张。
- 新机制只能降低误报，却重新放行已知严重越界，拒绝替代。
- 需要人工预先写入要发现的区分，撤回自动发现能力的主张。

---

# 七、合入与退役纪律

旧系统退役必须有逐项对应关系，至少记录旧资产、现有消费者、新实现、核验范围、无法迁移的部分和最后一份可重放证据。

尤其要保留现有桥的逐前提核验纪律。[`wen/bridges/README.md`](../../../wen/bridges/README.md#L7-L54) 明确要求桥接不借用两端目标定理证明它们“等价”，并检查实际依赖路径。这项要求比单纯 Lean 编译通过严格得多。

涉及现役原生组件迁移时：

```bash
node --no-maglev wen/tests/run_wen4_all.mjs \
  --only cargo-test-wen-native-crates,retirement-inventory,wen-bridges-verify
```

若修改现役展开器、`wen-ti`、`wen-li`、`wen-referee`、`wen-skin` 等影响迁移账本的组件，[`wen/crates/daoli-wen-port/tests/ledger.rs`](../../../wen/history/wen4-archive/crates/daoli-wen-port/tests/ledger.rs#L4-L11) 还明确要求运行被忽略的完整测量：

```bash
cargo test --manifest-path wen/Cargo.toml \
  -p daoli-wen-port --test ledger -- \
  --ignored --test-threads=1
```

每次合入前：

```bash
python3 -B -O wen/scripts/cutover_verify.py --static-only
```

另一个容易漏掉的事实是 [`wen/scripts/cutover_verify.py`](../../../wen/scripts/cutover_verify.py#L2437-L2456) 的 `--with-cargo` 实际执行的是 `-p daoli-cgg`。新增原生 crate 需要在 [`wen/tests/run_wen4_all.mjs`](../../../wen/tests/run_wen4_all.mjs) 中显式登记，不能假定该参数已经覆盖它们。

重任务按 [`AGENTS.md`](../../../AGENTS.md#L114-L123) 检查负载、避免重复、后台留日志，完整阶段门禁留到阶段末。

---

# 最终判断

我会保留六器官中的所有**能力需求**，撤回其不可约性和已经得到共同证明的主张，并把原生系统的边界收成下面四条：

1. **形式核**核验判断、身份和具体依赖。
2. **受控语言及其展开证据**负责保住原句、绑定与作用域。
3. **现实证据与行动协议**负责适用、失效、期限和实际执行。
4. **非受信搜索与镜面**提出解释、候选、反例和待补义务。

跨主体同步是第三、第四部分之间的协议。`CoverSite` 与 `ScopedCharts` 属于语言和库的语义。凝结和退场属于已核验资产的演化治理。

**第一项值得投入的成果，是让系统同时做到两件事。**

改掉「器守不竭」真正使用的前提，原证明就不能继续蒙混过关。雪蟹观测的口径发生变化，旧应用判断就不能继续凭同一个比例和一条零公理定理获得放行。

如果这两件事做不到，建完六器官也只是把过去的失败组织得更漂亮。

---

**Astra 自身核验声明：** 本次仅执行了只读源码、文档、账本、Git 基线及差异检查。未修改文件，未运行 Rust 测试、Lean 构建、实证复算或仓库门禁。上述运行结果数字均来自直接阅读的材料，指出的运行路径为静态审阅推论。新增接口、crate 和测试名称均为设计建议。全量检验依仓库纪律留至实施阶段末。

---

<a id="factual-verification-notes"></a>
## 附：编排会话独立事实核验记录（Factual Verification Notes）

本节记录写入报告前由编排会话直接读取仓库文件、Git 历史与测试/脚本源码后确认的事实（仅作只读核验，未修改源码、未运行全量测试）：

1. **Git 基线与工作区状态：** `git rev-parse HEAD` 与 `git rev-parse main` 确为 `cda2dfaf772f415799b5e4df4ab0b5d9b26f8e1b`；`docs/design/nature-of-wen/` 与 `formal/Dao/Core/SerialStream.lean` 处于未跟踪状态，`formal/Dao/Core.lean`、`formal/Dao/Test/Axioms.lean`、部分 `empirical/ecological/ebs-snow-crab-v1/` 与 `mirror/` 文件确有未提交修改。
2. **P0-1 / `daoli-wen-ti` 与 `daoli-wen-dong`：** 实核 [`store.rs#L324-L326`](../../../wen/crates/daoli-wen-ti/src/store.rs#L324-L326) 的 `admit_ning` 确拒绝 `CommitError::DuplicateFace`；[`verdict.rs#L220-L248`](../../../wen/crates/daoli-wen-dong/src/verdict.rs#L220-L248) 的 `Witness::recheck` 确因仓库按面存单一单元而不得不走 `twin_gates` 重查候选自己的隐藏体。
3. **P0-2 / 自产预期目标闭环与账本：** 实核 [`daoli-wen-core/src/elab.rs#L85-L102`](../../../wen/crates/daoli-wen-core/src/elab.rs#L85-L102) 的 `ElaboratedWorkspace::bundle_and_goal_for` 确将 `root_decl.precond.clone()` 与 `root_decl.ty.clone()` 填入 `GoalFrameV2`；[`statement_fidelity_ledger.json#L126-L135`](../../../wen/spec/statement_fidelity_ledger.json#L126-L135) 确将 `器守不竭` 记为 `RetentiveSafe / template / not_yet_formalised`。
4. **P0-4 / 现实回执错误放行路径与雪蟹口径错位：**
   - `git show main:mirror/receipt_adapters.py`（L273–L290）与 `git show main:mirror/thermometer.py`（L105–L114、L382–L388）确如所述；
   - 当前工作区 [`mirror/receipt_adapters.py#L397-L433`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L433) 与 [`mirror/thermometer.py#L113-L129`](../../../mirror/thermometer/operational.py#L113-L129)（及 [`L539-L554`](../../../mirror/thermometer/operational.py#L539-L554)、[`L608-L622`](../../../mirror/thermometer/operational.py#L608-L622)）确仅核对 `r.verified and not r.stale and not r.mismatched and r.trust_level in (...)`，未校对回执命题归属、支持/驳回方向及行覆盖；
   - 工作区 [`verify_balance_rejection.py#L32-L38`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L32-L38) 确使用 `"2018"`..`"2021"` 键，而 [`results/balance_rejection_report.json#L17-L22`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L17-L22) 仍保留 `"2017/18"`..`"2020/21"` 键；[`verify_balance_rejection.py#L107-L120`](../../../empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py#L107-L120) 做全表与冻结哈希相等校验，而适配器仅核对总量与比例字段。
5. **P1-1 / P1-2 / P1-3：** 实核 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean)、[`MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L105-L110)、[`Openness.lean#L238-L257`](../../../formal/Dao/Core/Kernel/Openness.lean#L238-L257)、[`wenli_abduce.rs#L698-L701`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/wenli_abduce.rs#L698-L701)（直接触发词确含 `"生生"`）、[`sitop_sketch.rs#L711-L752`](../../../history/wen-legacy-archive-20261226/cgg/daoli-cgg/src/sitop_sketch.rs#L711-L752)（第 750 行传入 `Vec::new()` 给 `unmapped_tokens`、第 751 行传入 `dropped`）、以及 [`08`](./08-slice2-admission-test.zh.md#L121) 与 [`09`](./09-slice3-blind-guardrail-test.zh.md#L151-L155) 复现命令指向会话目录 `scratch/` 脚本，均与报告一致。
6. **复用表、基线数字与门禁路径：** 实核 [`daoli-wen-ti`](../../../wen/crates/daoli-wen-ti/src/store.rs)、[`daoli-wen-li`](../../../wen/crates/daoli-wen-li/src/nbe.rs)、[`daoli-wen-core`](../../../wen/crates/daoli-wen-core/src/lean_export.rs)、[`daoli-kernel-v2`](../../../wen/crates/daoli-kernel-v2/src/env.rs)、[`statement_fidelity_ledger.json#L2371-L2380`](../../../wen/spec/statement_fidelity_ledger.json#L2371-L2380)（`84 / 172 / 148 / 24`）、[`exec_noop_ledger.json#L5-L15`](../../../wen/spec/exec_noop_ledger.json#L5-L15)（`368 / 4038`、`482`）、[`native_corpus_e2e.rs#L33-L36`](../../../wen/crates/daoli-wen-referee/tests/native_corpus_e2e.rs#L33-L36)（`31 / 1097 / 541 / 539`）、[`cutover_verify.py#L171-L175`](../../../wen/scripts/cutover_verify.py#L171-L175)（及 [L2676–L2692](../../../wen/scripts/cutover_verify.py#L2676-L2692) 执行 `-p daoli-cgg`）及 [`verify_bridges.py#L41-L45`](../../../wen/bridges/verify_bridges.py#L41-L45)（及 [L433–L456](../../../wen/bridges/verify_bridges.py#L433-L456)）均完全属实。
