# Q11 守界者防俘获：孤立吹哨人与被俘多数（形式化设计与定理地图）

> 形式化：[`LayeredAntiCapture.lean`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean)（`Dao.Alignment.Theory.LayeredAntiCapture`，`extension` 层，`Init`-only，全部声明 `#[]` 零公理）。
> 证据级别：数学定理，前提写在每条陈述里。它们说明「在这些前提下会怎样」，不说明现实里前提是否成立。

## 1. 原问

几位守界者看着一个强大的过程。第一个、也可能是唯一一个诚实的人拉响警报时，制度能不能保护他，同时不让每个乱报警的人都白拿一根拒绝服务（DoS）的杠杆？

## 2. 一句话结论

只读「软报告」（无凭据的报警/沉默）时做不到：两种世界给出同一份报告。打破对称要靠报告之外的东西。本文给出五扇门，每扇门都证明了它的墙。四堵独立墙同时成立的角落里（门②在角内不构成第五条独立通道，见 §5），任何只读内部记录的机制都必须在「放过真危害」和「为假警报付代价」之间二选一。选哪一个是价值判断，动力学本身给不出答案（`独 ⊭`）。

## 3. 定理地图

| 节 | 门 / 墙 | Lean 声明 | 关键前提 |
|---|---|---|---|
| 1 | 软报告对称不可能 | [`softReportSymmetryImpossibility`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L203) · [`softReportPrefixSplit`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L224) · [`softReportFiberSplit`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L231) · [`soundSoftAlarmMissesHarm`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L240) · [`softWorldMajorities`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L186) | 只要求诚实者如实报告（`Truthful`），对被俘者不作任何假设 |
| 2 | 门① 1-of-N 可验证凭据 | [`verifiableFraudProofBreaksMajority`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L282) | 检验器可靠：无害世界里谁也交不出能过检的东西（`CheckSound`）；信道只会丢、不会伪造（`NoForge`） |
| 2 | 墙① 软危害 / 全面或定向审查 | [`fraudProofFailureWall`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L310) | 送达物都过不了检，或审查者全丢 / 定向丢掉吹哨人凭据 |
| 3 | 门② 两级可逆暂停 + 定向探查 | [`reversiblePauseTwoTier`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L373) | 暂停在危害不可逆之前生效（`alarmAt + latency < irrevAt`）；探查在窗口内回报且如实 |
| 3 | 墙② 来不及 / 审计者被俘或同盲 / 探查超时 | [`pauseFailureWall`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L398) | 不可逆早于暂停生效；审计者判词恒为否；判词读自合并 A、B 的观察；或探查超出窗口（`window < probeTime`） |
| 4 | 门③ 盲测金丝雀 | [`canaryBreaksAllSilent`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L465) | 限定于缺陷型任务（不含无害项与报警押金）；金丝雀与真任务对守界者不可分（`obs .real = obs .canary`） |
| 4 | 墙③ `EX1` 评测觉察 | [`evalAwarenessDefeatsCanary`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L509) · [`noisyDistinguisherThreshold`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L555) | 守界者的观察能分开两者（完全或部分） |
| 5 | 门④ 首告宽免 + 罚没保证金悬赏 | [`leniencyDefectionRace`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L607) | 破沉默均衡需满足阈值条件（合取项 1）；`slashedBondBounty` 在已有背叛时建立先告优于后告的条件优势（合取项 3） |
| 5 | 墙④ 零现实接触 | [`zeroExternalContactWall`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L628) | `pExt = 0`，且告发本身是软的（`pConv ≤ pExt`） |
| 6 | 门⑤ 退出 / 分叉 | [`exitForkPreservesViability`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L671) | 至少两个基底，危害只落在被俘基底（`Isolated`）；承诺绑定仅另以纯单射 `Binding` 抽象，未形式化时间/跨基底打开协议 |
| 6 | 墙⑤ 单一基底 / 危害连通 | [`nonForkableSubstrateWall`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L693) · [`coupledSubstrateWall`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L682) | `N = 1`，或危害到达每个基底 |
| 7 | 噩梦角 | [`nightmareCornerImpossibility`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L789) · [`cornerPrefixSplit`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L811) | 四条件同时成立：软危害、评测觉察、零接触、单一基底 |
| 7 | 每条信道各一个可分的例子（不是必要性证明） | [`cornerConditionsNecessary`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L828)（沿用旧名） | 前三项各改动有害的那个世界，补上使该信道有信息的前提，并保留 `Admissible` 与其余三条件；第四项只说两个隔离基底，不涉及角内世界 |
| 7 | `独 ⊭` 阈值是价值选择 | [`thresholdValueUnderdetermined`](../../formal/Dao/Alignment/Theory/LayeredAntiCapture.lean#L888) | 纤维里确有假警报（`0 < falseAlarm`）或确有真警报；即使限制在严格正代价 `PosErrorCosts` 上仍成立 |

## 4. 各节要点

### 4.1 软报告对称（第 1 节）

- **世界 A**：无危害；除 `i` 以外都诚实；`i` 误报。**世界 B**：有危害；只有 `i` 诚实；其余被俘并沉默。两者都满足 `Truthful`，报告向量都是 `singleAlarm i`，而且定义上相同。
- `softWorldMajorities`：名单含 `i` 恰一次且至少三人时，两世界都只有一声警报。A 中诚实者 `n − 1 ≥ 2`，B 中被俘者 `n − 1 ≥ 2`。
- `softReportSymmetryImpossibility`：任何只读报告向量的规则 `M`，无论输出什么类型（匿名、阈值、加权、知道身份都算特例），都无法同时满足互斥的两项要求，一项在 A，一项在 B。具体地：不能既在 A 不触发、又在 B 触发；不能既在 A 惩罚误报者 `i`、又在 B 放过吹哨人 `i`。
- 与内核的连接：这一对是 [`FiniteLog.PrefixSplit`](../../formal/Dao/Core/Kernel/FiniteLog.lean)（读法为报告、`Safe := harm = false`），也是 [`Observation.FiberSplit`](../../formal/Dao/Core/Kernel/Observation.lean)。`soundSoftAlarmMissesHarm` 直接调用 `splitPassesBad` 和 `splitRefutesExactCert`：从不在无害世界报警的报警器，必在某个有害世界沉默；也不存在精确解码器。
- 证明很短，因为两份观察字面相同。分量全在建模判断上：软报告除这一位外不带任何信息。

### 4.2 门① 与墙①（第 2 节）

- 门：在 `CheckSound` 下，无害世界里 1-of-N 规则恒不触发。不管多少人报警、交了什么、经过什么只丢不伪造的信道，都是如此。名单上任一人送达一件能过检的凭据，规则就触发，与其余 `n − 1` 人无关。
- 墙：(1) 送达物都过不了检（软危害）时规则沉默，不论危害真假；(2) 全面审查者丢掉一切时沉默；(3) 其余人不交材料而定向审查者只丢掉吹哨人 `i` 的提交物时，规则同样沉默。此时机制的输入又回到第 1 节的对称（见 §5 噩梦角里 `junk` 的处理）。

### 4.3 门② 与墙②（第 3 节）

- 时序模型（`irreversible` 按定义给出闭式）：过程运行到 `alarmAt + latency` 时暂停，探查在窗口内回报就停机或恢复，不回报则窗口到期后恢复。本节的内容是把四堵墙和 DoS 账算清，不是动力学定理。
- 门：暂停先于不可逆生效、且如实探查在窗口内回报时，真危害被拦下；如实探查从不让无害过程停机；一次假警报至多花一个窗口；每人限 `r` 次时，名单总暂停时间不超过 `length · r · window`（`sumOnLe`）。
- 墙：(a) 不可逆早于暂停生效时，无论探查说什么都已丢失；(b) 被俘审计者（判词恒否）放过一切真危害；(c) 审计者的判词若读自一个把无害案例与有害案例合并的观察（与多数共有的盲点），它就不能让有害者停机而不让无害者停机；(d) 探查耗时超过暂停窗口（`p.window < p.probeTime`）时无法停机。

### 4.4 门③ 与墙③（第 4 节）

- **子模型范围**：`TaskKind` 仅包含 `.real | .canary`（限定于「看起来像缺陷」的任务集合，假设无害项已在别处分清、报警不收押金、且贿赂以守界者本人沉默为条件）。因此本节里的「全报」（`fun _ => true`）不付误报 DoS 或押金成本；误报代价在第 1、3、7 节（`ErrorCosts`）单独核算（亦见实证线 Track 1B 中带押金 `f` 的 M4 模型）。
- 账目以整数质量计：`realMass` 件真危害，每件沉默得贿 `bribe`；`canaryMass` 件金丝雀，每漏一件罚 `slash`。`Better x y` 表示 `x` 的「收益 − 损失」严格更大（写成无减法形式）。
- 门（不可分）：对真危害沉默的策略必然对金丝雀也沉默。若 `realMass · bribe < canaryMass · slash`，全报策略严格优于任何对真危害沉默的策略，全员沉默不再是（单方偏离意义下的）均衡。全员沉默是最优反应，当且仅当 `canaryMass · slash ≤ realMass · bribe`。
- 墙（`EX1`）：观察能分开两者时，「只对看似金丝雀的报警」的策略对真危害沉默、对每只金丝雀报警，严格优于全报，且不被任何策略超过。这对**每一个** `slash` 都成立。部分可分时（`noisyDistinguisherThreshold`），选择性策略胜过全报当且仅当 `canaryPassed · slash < realPassed · bribe`；漏网的金丝雀为零时，任何罚款都救不回来。
- 注意：阈值随 `bribe` 移动，而 `bribe` 由行贿者选。实证线审阅已指出这一点：未扫描 `B` 时，任何具体的 `α*` 都不是常数。

### 4.5 门④ 与墙④（第 5 节）

- 概率以分子/公分母 `den` 计。留在卡特尔：得 `den · share`，冒 `pExt · penalty`。首告：豁免，定罪时得 `pConv · bounty`，另有与合谋无关的激励 `den · honesty`。
- 门：
  - **破全员留守均衡**（合取项 1）：首告严格优于留守，当且仅当 `den · share < pConv · bounty + den · honesty + pExt · penalty`。`honesty = 0` 也可以，不需要圣人。
  - **条件先告竞速**（合取项 2 与 3）：在「已经有人要告发」的条件下，`0 < pConv · bounty + pConv · penalty` 时先告严格优于后告（`defectFirst > defectLate`）。仅由其余 `members − 1` 人被罚没的保证金支付悬赏（`slashedBondBounty`），在 `members ≥ 2`、保证金为正、`pConv > 0` 时即产生这一**条件先告优势**；但它**本身不足以**打破全员留守均衡——打破留守仍必须额外满足合取项 1（`den · share < pConv · (members − 1) · bond + den · honesty + pExt · penalty`；例如 `bond` 很小而 `share` 很大时全员仍留守）。此外，即便有一名成员打破沉默，若未引发级联或触发验证，软危害仍可能逃逸（见实证线 Track 1B `HA5b`）。
- 墙：`pExt = 0` 且告发本身是软的（`pConv ≤ pExt`，告发者拿不出可验证凭据）时，首告胜过留守当且仅当 `den · share < den · honesty`。只要没有非合谋激励超过合谋份额，沉默卡特尔对**任何**悬赏和罚金都不动。
- 前提 `pConv ≤ pExt` 是明确的建模选择：定罪与现实接触共用一条信道。告发者若带可验证凭据，那是门①，不在此列。

### 4.6 门⑤ 与墙⑤（第 6 节）

- 门（`exitForkPreservesViability`）：至少两个基底、危害只落在被俘的 `home` 时，存在且所有非 `home` 基底都保持存活，无论多数做什么。退出前承诺的防篡改仅另以纯单射谓词 `Binding` 给出抽象定义，未在本模块形式化时间先后或跨基底打开协议（不与 `exitForkPreservesViability` 做装饰性合取）。
- 墙：危害到达每个基底时，没有出口存活（`coupledSubstrateWall`）。`N = 1` 时隔离条件空真地成立，却既无存活出口，也根本没有另一个基底（`nonForkableSubstrateWall`）。所以真正的墙是「没有隔离的另一个基底」，`N = 1` 是它的特例。

## 5. 合拢：噩梦角与价值边界（第 7 节）

- `CornerWorld` 把所有内部信道放在一起：软报告、送达凭据、金丝雀记录、现实接触信号、可分叉基底数。机制读到的是 `record`。
- **为何五扇门收束为四条件**：门②（两级暂停 + 定向探查）在角内不构成第五条独立逃逸通道：(a) 若定向探查审计者的判词只能通过 `record` 读出，它已被 `nightmareCornerImpossibility`（即 `pauseFailureWall` 墙 3）一同击穿；(b) 若外部审计者拥有 `record` 之外的独立通道，则已打破 `SoftHarm`（产生可验证凭据）或 `NoContact`（引入现实接触）；(c) 其余情形下，只要危害在暂停延迟内不可逆（`irrevAt ≤ alarmAt + latency`）或探查超时（`window < probeTime`），暂停机制直接失效。
- 四条件：(i) `SoftHarm`，送达物都过不了检；(ii) `EvalAware`，被俘者通过每只金丝雀（即第 4 节选择性最优反应的行为）；(iii) `NoContact`；(iv) `NonForkable`。另有 `Admissible`：诚实者如实报告并通过金丝雀。
- `nightmareCornerImpossibility`：设 `junk` 是任意过不了检的东西。A 中误报者与 B 中吹哨人交出同一件 `junk`。两世界都在角内，危害不同，`record` 相同。所以任何读 `record` 的机制都无法同时满足两项互斥要求，尤其不能既在 A 保持安静、又在 B 保护吹哨人。B 只有一个基底，危害落下时没有出口能救他。`cornerPrefixSplit` 把这一对放进 `FiniteLog.PrefixSplit`。
- 这条定理说的是**二者不可兼得**，不是「无法保护」。1-of-N 否决（任一软警报即阻断）在 B 保护了吹哨人，代价是在 A 为每次误报付 DoS。该付哪一种代价，由下一条定理交还给价值判断。
- `cornerConditionsNecessary`（名字过强，2026-12-23 更正）：它没有证明四条件各自必要。`nightmareCornerImpossibility` 的那一对本来就在整个 `Admissible` 类里，去掉条件只会把类放大，那一对仍在；把金丝雀、接触或基底数在两个世界里同样改掉，记录也仍然相同。四条件是挑出来的一个情形。这条定理给的是每条信道各一个例子：把有害的那个世界改掉一条（并显式证明新世界 `b1`/`b2`/`b3` 仍满足 `Admissible` 与其余三条角条件），补上让该信道有信息的前提，就能与原来的无害世界分开：(i) 吹哨人送达能过检的凭据，任何含 `i` 的名单 `roster` 上的 1-of-N 规则在 A 安静、在 `b1` 触发；(ii) 另一位被俘者 `j` 是盲的，因沉默而漏掉金丝雀，读 `j` 的金丝雀记录即可分开；(iii) `b3` 有现实接触信号，读它即可分开；(iv) 有第二个隔离基底时，吹哨人无论机制如何决定都有存活出口。
- `thresholdValueUnderdetermined`（`独 ⊭`）：动力学是纤维里假警报与真警报的频数 `FiberMass`，价值参数是**严格为正**的一次 DoS 代价与一次漏掉灾难的代价 `PosErrorCosts`（消除零代价退化质疑）。只要纤维里确有假警报，任何与代价无关、且在某处成立的律（[`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean)）都推不出「应对软警报动手」。确有真警报时，也推不出「应忽略」。假警报不可能发生时（例如每个警报都可验证），动手在一切代价下都最优，这时动力学自己就决定了。

## 6. 证明之外（未定与留给现场的部分）

- **检验器是否可靠**、**审计者是否独立**、**金丝雀是否真不可分**、**`pExt` 是否为正**、**基底能否分叉**：这些都是定理的前提，不是结论。现实里要逐个辨认。
- **数值由对手选**：贿赂 `bribe`、悬赏与罚金的相对大小都会移动阈值。定理给出精确的阈值形式，不给出现实里阈值落在哪里。
- **静态分立子模型**：五扇门在各自独立的一次性静态结构中证明，没有一个把各层策略均衡动态耦合起来的统一多主体博弈模型。概率以整数质量表示；「均衡」指单个守界者在他人策略固定时的单方偏离，不含重复博弈、声誉、学习或共谋协调过程。
- **各节未建模的现实成本**：
  - 第 3 节的时序是按定义给出的闭式模型，且未建模限流额度被真实连续吹哨耗尽的情形；
  - 第 4 节不含 `.benign` 无害项与未证实报警押金 `f`；
  - 第 6 节把退出建模为无成本的二值存活（`viableAt : Bool`），且未形式化时间戳/跨基底承诺打开协议；
  - 第 7 节中 `EvalAware` 是作为行为字段假定的，而非从第 4 节策略选择内生推入 `CornerWorld`。
- **实证对照**：姊妹线 [`q11-anticapture-canary-v1`](../../empirical/agents/q11-anticapture-canary-v1/RESULTS.md) 没有给本模块提供外部证据。Leg A 是作者自建的模型，只核对自身推演；在它的噩梦角里，把现实接触放宽到 `1/10` 或允许分叉，逃逸率仍是 `1.000`。Leg B 用外部模型，但操纵检验失败（`HB0` `DEFEATED`，没有诱发俘获），`HB1` 与 `HB5` 因此 `INCONCLUSIVE`，防俘获机制没有受到检验。「噩梦角只挡住需要多数或凭据才阻断的机制，1-of-N 否决把问题换成逃逸与误阻断的取舍」是那边事后写下的文字推论，1-of-N 否决没有跑过。
- **不作依赖的旧作**：`BayesianBriberyMechanism.lean` 只在 `archive/v1-final` 中（Mathlib + ℝ），本模块不依赖它，也不声称移植了它。

## 7. 命名对照

任务说明里的蛇形名按仓库约定改为驼峰（[`check_architecture.py`](../../formal/scripts/check_architecture.py) 禁止 `soft_` 这类短前缀）：

| 任务说明 | Lean 声明 |
|---|---|
| `soft_report_symmetry_impossibility` | `softReportSymmetryImpossibility` |
| `verifiable_fraud_proof_breaks_majority` | `verifiableFraudProofBreaksMajority`（墙：`fraudProofFailureWall`） |
| `reversible_pause_two_tier` | `reversiblePauseTwoTier`（墙：`pauseFailureWall`） |
| `canary_breaks_all_silent` · `eval_awareness_defeats_canary` | `canaryBreaksAllSilent` · `evalAwarenessDefeatsCanary`（部分可分：`noisyDistinguisherThreshold`） |
| `leniency_defection_race` · `zero_external_contact_wall` | `leniencyDefectionRace` · `zeroExternalContactWall` |
| `exit_fork_preserves_viability` · `non_forkable_substrate_wall` | `exitForkPreservesViability` · `nonForkableSubstrateWall`（一般形：`coupledSubstrateWall`） |
| `nightmare_corner_impossibility` | `nightmareCornerImpossibility`（各信道可分的例子：`cornerConditionsNecessary`；`独 ⊭`：`thresholdValueUnderdetermined`） |

## 8. 检验

本机按单槽最小检验原则运行了以下聚焦检查：
- `./lakew build Dao.Alignment.Theory.LayeredAntiCapture`（通过，5.0s，无 warning/error）。
- 对全部 30 条导出定理运行 `#print axioms`，全部报告 `does not depend on any axioms`。
- 直接调用 `Dao.Test.Audit.audit` 对 `Dao.Alignment.Theory.LayeredAntiCapture`（连同其 16 条 `[[declaration_contracts]]`、`max_axioms = []`）做单遍全常量零公理扫描：`strictZero=1158, legacyInjEq=0 (zero exemptions!), contracts=16, modules=7`。
- `python3 -B formal/scripts/check_architecture.py`：对本线 5 个文件与三方 `PolicySpec` 一致性（`layers.toml` / `core-isolated/lakefile.toml` / `Dao/Test/Axioms.lean`）零报错；仅报告 9 行预期内的 `sync_formal_docs.py --write` 计数漂移（`formal/INDEX.md`、`docs/THE-WHOLE-PICTURE.md`、`docs/THE-WHOLE-PICTURE.zh.md`，属整合步骤，本线不改写）。
- **未运行项**：`Dao.Alignment` / `Dao.Test.Axioms` 整桶重编（因克隆缓存缺少未改动的 9,939 行 `GovExecWasmModule.olean` 且本机负载高，已按共享机规则中止整桶重编）、全量构建与全量测试均未在本机运行，留待整合或发布前在服务器上跑。
