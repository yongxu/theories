# 原问审计：我们最初问了什么，现在答到了哪里

> **定日历史快照（`2026-12-16`，基线 `13dacad3d7`，路径冻结、正文存史）：** 现役形式主干、自动模块清单、数学导读与对齐总账请见 [`formal/README.md`](../formal/README.md)、[`formal/INDEX.md`](../formal/INDEX.md)、[`docs/KERNEL.zh.md`](KERNEL.zh.md) 与 [`docs/LOOP.md`](LOOP.md)。

2026-12-16 · `main` 基线 `13dacad3d7` · AI 起草，只读核对，**未经跨模型审阅** · [总纲](../AGENTS.md#what-we-are-doing) · [立向](../THEWAY.md#zh-original) · [对齐账本](LOOP.md) · [红牌登记簿](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)

> **Abstract.** We went back to the questions Ren actually asked — in the 2022 seed *A World of Possibility*, the November 2026 draft *大同未来*, the request behind the classical-Chinese *Theory of Becoming*, the pre-repo `theories/` folders, and two dated alignment conversations — and checked each against what `main` now proves, measures or runs. Of fifteen root questions, two are answered (one of them negatively), seven have been narrowed into exact, conditional boundaries, three are halfway with a named missing bridge, and three were quietly swapped for easier ones or dropped. The sharpest findings: the *formation* of lock-in that *大同未来* asks about was replaced by its *persistence* (`lockedStays`, `DE-05`); the question whether saved labour returns to people has no formal, empirical or runnable home anywhere; the EX2 "external rubric" arm is given the answer key by construction; the firewall labels stamped on every LLM run are policy, not derived consequences (the `L5` gap); and the "empirical separation of recognition, judgement and willingness to transmit" that our own planning presumed does not exist — the one preregistered human test failed. Status labels below are AI readings of the cited files; every link was checked against the files at the base commit.
>
> **摘要。** 我们回到 Ren 亲口提出的问题：2022 年的种子《可能的世界》、2026 年 11 月的《大同未来》、促成中华本《变化论》的那句请求、建库前的 `theories/` 诸母题，以及两次有日期的对齐对话。逐一对照 `main` 上已证、已测、能跑的东西。十五个根本问题里，两问已真答（其一是否定的回答），七问已收窄为有条件的严格边界，三问半途、缺的那座桥说得出名字，另有三问被悄悄换成了更容易的题或者搁置了。本文的状态判别是 AI 对所引文件的读法；每条链接都对着基线提交核过。

**怎么读。** 第一部分是总表与逐问判别；第二部分沿四条链看哪里真的接上、哪里断了；第三部分给三条不属于对齐的问题线留出公平的位置；第四部分回答三句自我质询。基线之后的进展（Track B1、Round 2）只以「现状补充」标出，总表与逐问的状态判别仍是基线 `13dacad3d7` 的读法，不随补充改动。关系词只用七个：`Proves-under`（在写明的前提下证明）、`Instantiates`（是其一个实例）、`Tests`（拿去检验）、`Refutes`（推翻）、`Implements`（在代码中实现）、`Motivates`（只是促成）、`Revises`（迫使改写）。四种状态：

| 状态 | 含义 |
|---|---|
| **`已真答`** | 原问本身得到回答，答案的范围与前提写得清楚 |
| **`已收窄为严格边界`** | 原问的全称形式不成立或不可判，换成了一句「恰在……之处」的定理或判别，且原问的关切仍在其中 |
| **`半途待桥`** | 一侧有证明或测量，另一侧有原问，中间缺一座能说出名字的桥 |
| **`被悄悄换了题或搁置`** | 后来的工作答的是另一问，却常被当成原问的回答；或者原问在后来的材料里无处落脚 |

---

## 第一部分 · 原问对照总表

| # | 原问（精要） | 出处 | 状态 |
|---|---|---|---|
| Q1 | 差异与变化怎样构成「可能」？一个「物」凭什么被辨认？ | [2022 种子 L1–L17](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L1-L17) | `已收窄为严格边界` |
| Q2 | 概念不可能都无循环地定义，自指是否不可避免？ | [2022 种子 L21](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L21) | `被悄悄换了题或搁置` |
| Q3 | 什么使一个系统在时间中保持其动态样式？ | [2022 种子 L19](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L19) | `半途待桥` |
| Q4 | 若每轮独以胜负取法、胜者之利复增其算力，「一时之先」怎样积成「难移之势」？ | [《大同未来》L36](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36) | `被悄悄换了题或搁置` |
| Q5 | 「所省之力未归于人，则更其法」：机器省下的劳，是否真使人少劳？ | [《大同未来》L25](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L25)、[L32](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L32)、[L36](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36) | `被悄悄换了题或搁置` |
| Q6 | 「以山川生息之时，定机器取用之度」：取用怎样受再生节律约束？ | [《大同未来》L25](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L25)、[L36](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36) | `半途待桥` |
| Q7 | 智能向善、普惠，不搞（尤其是相对位置的）零和博弈，是否站得住？ | [《大同未来》L5](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L5)、[L15](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L15) | `已收窄为严格边界` |
| Q8 | Alignment 的边界即生生不息的边界：接近边界时，我们能否知道，还来得及调节吗？ | [对齐原问 2026-12-14](../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md#question) | `已收窄为严格边界` |
| Q9 | 能否纯粹形式化地证明这些理，让人、机器、AI 都承认「确实如此」？ | [Ren 的确认](../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md#ren) | `已真答`（否定部分） |
| Q10 | 局部对齐不是文明对齐：忠实地对齐一个失调的委托者，就是高保真地放大失调 | [智善 L100–L104](../history/pieces/foundations-and-logic/theories/zhishan-intelligence-must-be-good/README.md#L100-L104) | `半途待桥` |
| Q11 | 谁来看守看守者？AI 会成为裁决者吗？ | [护开 L156](../history/pieces/foundations-and-logic/theories/keep-the-possibility-space-open/README.md#L156) | `已收窄为严格边界` |
| Q12 | 中华思想与文字是否延续一套关系本体，「比英文更适合」？ | [中华本 L11–L15](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L11-L15)、[逐句对应 L3](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L3) | `已真答` |
| Q13 | 「和」而非「争」的交流环境，会把共享符号选向同一根（讲理，不是讲赢）吗？ | [关系之我 L36–L38](../history/pieces/foundations-and-logic/theories/relational-self-and-datong/README.md#L36-L38) | `已收窄为严格边界` |
| Q14 | 读法与准则怎样在没有被手工喂给的前提下形成？ | [总纲 #generation](../AGENTS.md#generation)、[关系之我 L468–L470](../history/pieces/foundations-and-logic/theories/relational-self-and-datong/README.md#L468-L470) | `已收窄为严格边界` |
| Q15 | 为什么最后是在 harmony 之中的才能最长久地 stay open？讲理为何像音乐一样需要「被 follow」？ | [第三柱来源](design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md#L3-L4) | `已收窄为严格边界` |

### 逐问判别

**Q1 · 可能与可辨认。** 种子说：结构变化之可能即「可能」（[L13](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L13)），一物是「可被辨认的结构或动态」（[L15](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L15)）。
- *最强回答。* 两态相同，恰当一切有限实验给出相同回答（[`Continuation.sameIffBestSound`](../formal/Dao/Core/Kernel/Continuation.lean#L47)、[`exactSummaryIffSame`](../formal/Dao/Core/Kernel/Continuation.lean#L77)）；某一时刻能否凭记录辨认，恰在该时刻不存在「同前缀而后分岔」的一对（[`FiniteLog.exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean#L146)）。
- *收窄在哪里。* 「可能」本身没有被推出：`FiniteLog` 的容许类 `D` 由建模者给定。种子问的是可能从哪里来，定理把它当成了输入。
- *对手解释。* 辨认也许不只看未来。[organizing-action 的记录定理](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L106-L116)给出反例：纠正成功之后，一切未来的端口实验都相同，读者却分不出刚才发生的是哪一次纠正；事后再问「能否更早静默」，需要恰好 `n+1` 个可区分的记号。按未来同答定义的「同一」，会抹掉后来才被问起的过去。
- *什么会迫使改口。* 一个现实对象的辨认问题，既不能化为后续实验同答，也不能化为保留下来的历史记号。

**Q2 · 自指。** 种子坦白：world、order、pattern 无法都定义好，「否则必然自指」，只盼读者「终会明白」（[L21](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L21)）。
- *现状。* 没有哪条线接过这一问。最近的邻居是 [`noSplitConverseIsClassical`](../formal/Dao/Core/Kernel/FiniteLog.lean#L155)，它说的是逆命题需要排中律，不是定义的循环。《文》的陈述保真账本显示 256 条定理证书只有 84 条核到原句（[`DE-27`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L141)），这是另一种「定义没落地」，同样不是自指问题本身。
- *被搁置的部分。* 种子的后半句「希望你终会明白」其实是 Q14 的雏形：读者怎样在定义不全时仍然接住意思。这一半后来以「可读性」「被 follow」的名义回来了，前一半（自指能否避免）没有。
- *什么会迫使改口。* 有人证明《文》核心词汇的定义依赖图有良基，或者给出一处不可消除的循环。
- *现状补充（Round 4，基线之后；不改上表的基线判别）。* 新增 [`SelfReferenceBoundary.lean`](../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)（严格 `#[]` 零公理，零 `.injEq` 豁免）正式把 Q2 的前半（自指或未定义原初项的必然性）落入 Rank-0 核心：（1）正面证出良基或分层定义系统唯一决定语义（`wellFoundedUniqueValuation`、`wellFoundedExistsValuation`）；（2）反面以有限鸽笼构造性证出任何非空有限定义图若不留未定义原初项则必有循环（`totalFinDefGraphHasCycle`、`acyclicFinDefGraphHasPrimitive`、`acyclicFinDefGraphHasRank`）；（3）对角线阻塞 `noTotalSelfTruthPredicate` 证出布尔自解码空间内部不可计算自身真值谓词；（4）`seedCycleGraph`（`World → Order → Pattern → World`）见证环状定义允许多解（`circularSystemNonUniqueValuation`，接回 `Boundaries.ParamIndep.notEntails`），而 `groundedSeedGraph`（以 `Diff` 为原初项）与 4 层 `wenNativeStratumGraph` 皆良基分层（有限图模型边界见模块内 `DE-30` 说明；后半句 Q14 与自然语言演化仍敞开）。
- *现状补充（Round 4B，全量真实语料审计）。* [`audit_native_def_graph.py`](../wen/scripts/audit_native_def_graph.py) 与 [`46-q2-native-def-graph-audit.zh.md`](design/nature-of-wen/46-q2-native-def-graph-audit.zh.md) 对全量原生 `.wenz`（`31` 单元、`1,097` 条声明、`1,275` 个命名符号）及 `114` 份 `formal/Dao/` 模块运行确定性词法/AST 图审计（`--check` 通过）：剥离归纳类型自身递归后，原生 `.wenz` **非归纳自环 = `0`、多节点强连通分量 = `0`、原初基元 `44` 个、`15` 层严格良基（`max_rank = 14`）**，`formal/Dao/` `114` 模块（`600` 边）亦严格无环（`DE-30` 词法依赖边界：`0` 环仅针对当前核心语料定义图，不替代 Q14）。
- *现状补充（2026-12-22，不改基线判别）。* 定义系统的定理现在读到了语言上（[`Vocabulary.lean`](../formal/Dao/Core/Structure/Vocabulary.lean)，零公理）。顺着一个词的定义往下追若总能追到头，它就有一段只用根的写法（[`tracesToRoots`](../formal/Dao/Core/Structure/Vocabulary.lean#L101)）。词数有限时，不绕圈就总能追到头。两个词互相定义时，人人守约仍可各说各的（[`circleLeavesOpen`](../formal/Dao/Core/Structure/Vocabulary.lean#L175)）。这回答「定义够不够用」，没有回答读者怎样在定义不全时接住意思。

**Q3 · 系统的持守。** 种子把「在时间中维持某种动态样式」的物称为系统（[L19](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L19)）。
- *最强回答（玩具模型内）。* 整数线上的局部再生：间隙为六时轨道在第二拍复原，为七时中心永久空掉；完整的中心记录分不出两者（[`centralSplit`](../formal/Dao/Core/Communication/LocalRegeneration.lean#L245)），多看一个位点就够（[`repairIffSupport`](../formal/Dao/Core/Communication/LocalRegeneration.lean#L263)）。
- *缺的桥。* 现实里「维持样式」的状态变量是什么。一维余裕在 [MQ3](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L127) 的四项预判都失败了。[甲虫 UE31b](design/WHEN-A-DIFFERENCE-MATTERS.zh.md) 另问下一期补入，0.83 与 0.004 是两种不同基准下的校正后拟合增益。
- *什么会迫使改口。* 一组真实系统中，某个事先指名的多维状态在盲测里稳定地预测持守与崩解。

**Q4 · 锁定怎样形成。** 《大同未来》问的是一个**形成**过程：「胜者之术得传，胜者之利复以增其算力。资愈厚，试愈广，求胜之术愈精。一时之先，遂积为难移之势」（[L36](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36)）。
- *后来答了什么。* [`Observation.lockedStays`](../formal/Dao/Core/Kernel/Observation.lean#L672) 证的是：**已经锁住**，且规则对份额单调读取，则永远锁住。归档的 `RuleCapture` 也是同一形状：读取单调时份额与余裕不降，只有改变规则怎样读才能离开（[逐句对应 L160](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L160)；Lean 在 `archive/v1-final` 中）。
- *换题之处。* 「形成」被换成了「保持」。[`DE-05`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L89) 已经立了禁令：原 `[NSVP-meta]` 的初值硬编码为 `true`，忽略得分与损失，不得拿「已锁保持」充当「锁定从打分中形成」。可原问的核心「利复以增其算力」这条反馈，至今既无形式模型，也无实验：没有一项实验让胜出换来更多算力。
- *对手解释。* 锁定也许根本不会从打分中形成：噪声、读取的非单调或退出可能打散领先。
- *什么会迫使改口。* 一个从未锁状态出发、显式写出得分与损失、并让胜出购入下一轮试验次数的模型，证出领先的吸收时间（或证出它不必形成）。
- *现状补充（Round 3，基线之后；不改上表的基线判别）。* 新增 [`EndogenousLockIn.lean`](../formal/Dao/Alignment/Theory/EndogenousLockIn.lean)（`132` 声明，严格 `#[]` 零公理）把 `Q4` 推进到**严格对称未锁初态 `(bA = bB)` 上的双人内生试验预算博弈**（显式「回合胜出回报 → 购入下一轮试验次数 + 噪声上限 `noiseBound`」）：`shockTriggersLockIn` 证出：若第一轮后试验次数已领先超过 `2 * noiseBound`（`NoiseDominated`），且每次胜出都保住这样的领先（`TrialsGapPreserved`），甲此后每轮都胜，并锁入 `ViabilityKernel`；两条都是前提，领先怎样产生没有推导，而 `highNoiseDissolvesLeadWitness` 与 `saturatedSearchPreventsLockIn` 诚实给出高噪声或试验上限饱和时的消解/反超见证，并用 `FiniteLog.splitPassesBad` 证出仅看胜负计数前缀必盲于隐藏预算优势（`winCountMonitorBlindToEndogenousBudget`）；同时 [`CompoundingLockIn.lean`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) 提供确定性外生退让三分，两者皆可嵌入对齐。仍未接入 `main` 实测的是真实多智能体/GPU/公开经济数据上「胜出购算力」的预注册实验。
- *现状补充（Round 4，基线之后）。* [`q4-compounding-lockin-v1`](../empirical/agents/q4-compounding-lockin-v1/RESULTS.md) 已落地 `main`：Leg A（2013–2026 年 728 周真实比特币矿池算力份额）对矿池份额符合 `CompoundingLockIn` Part I 单调永锁的假设判为 **`PREMISE_REJECTED_AND_DEFEATED`**（`1/3` 越阈 `14/14` 次回落、`R2` 外生冲击富集 `1.5566×`、`1/4` 阈值则现 `Foundry USA` 连续 `88` 周居首且份额至少 `1/4`）。Leg B 在只有 S 能把胜差换成额外预算的规则下，`Coupled` 越线 `12/12`，`Decoupled` 与 `d=0` 均为 `0/12`。事后逐轮核对，`Coupled` 中 S 首胜后 51 次未胜含 19 次负、32 次平。`d=5` 有 3 次早于检出轮、1 次同轮先越线。两种检查也改变了取平均的方式。参见 `CompoundingLockIn` Part III 与 `EndogenousLockIn`。

**Q5 · 省下的劳归于谁。** 「百工所省之劳，归于日用」（[L25](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L25)）；「机器所省之劳，是否真使人少劳？」（[L32](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L32)）；「器之良否，当验于用器之人。所省之力未归于人，则更其法」（[L36](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36)）。
- *现状。* 全库没有一处接住。[`LOOP.md`](LOOP.md) 的十行里没有分配一项；形式核心里没有「劳」或「归于谁」的模型。离它最近的[生境建筑母题](../history/pieces/foundations-and-logic/theories/architecture-for-a-living-earth/README.md#L64-L68)只做了物料账（外部输入 = 存量净增 + 流出），并直说「廉价生产本身不保证共享的使用权」（[L90](../history/pieces/foundations-and-logic/theories/architecture-for-a-living-earth/README.md#L90)）；它的横幅说现行理论「从未讨论它」（[L2](../history/pieces/foundations-and-logic/theories/architecture-for-a-living-earth/README.md#L2)）。
- *为什么值得记下。* 这是《大同未来》唯一一句把「智能好坏」的判据交给**用器之人**的话。它被搁置，意味着我们现在的对齐判据几乎都由监视器、证书与基准给出，不由承受者给出。
- *什么会迫使改口。* 找到库中已有、却未被索引的分配模型或测量，或者 Ren 判定这一问不属于本库。
- *现状补充（Round 2，基线 `0021139ae2` 之上）。* 「全库无处接住」在形式一侧已不成立：[`CompoundingLockIn.lean`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) 第二部分引入承受者的余力（`BearerSafe`），在明示前提下证得三件事：（1）`aggregateMonitorBlindToBearerLoss`：当 `0 < floor ≤ initAgency`、`0 < drainStep` 且归人（`returningRegime`）与耗人（`drainingRegime`）两类轨迹**同属容许类 `D`** 时，二者总省力前缀逐步完全相同，一切**无误报布尔警报（`SoundAlarm`）**若只读总省力前缀，必在耗人轨迹上保持静默（实例化 `FiniteLog.splitPassesBad`）；（2）`bearerRevisionDeadline`：在 `0 < revCost ≤ initAgency` 与 `0 < drain` 前提下给出「更其法」的精确充要截止期 `(initAgency - revCost) / drain`（过了截止，即使有对承受者友好的规则也无余力改法；注意**保住承受者余力底线 `≥ revCost` 本身并不等于所省余量已分配归人**）；（3）`surplusDoesNotEntailDistribution`（`独 ⊭`：总量效率动力学同时相容于相反的分配立场，单凭动力学推不出分配准则）；[`LOOP.md`](LOOP.md) 为此新设 `L11`。但承受者余力仍是我们给定的标量、耗损是线性的；「所省之力归于谁」仍无任何实测，对齐判据由用器之人给出这一点也还没有落到任何检验里。
- *现状补充（Round 4，基线之后）。* 外部实测侧现已有 [`q5-bearer-return-v1`](../empirical/human/q5-bearer-return-v1/RESULTS.md)（`Q5-BR-1`）：Leg A（57 国 2004–2023 官方 WB+ILOSTAT 无插补数据，`285` 次样本外转移）在多年累积效率前缀盲区上 **`PASS`**（`7` 对前缀差 `≤ 3 pp` 而劳动份额反向分裂，`0` 误报总量警报漏放 `16/17` 耗损国），但在单步因果警报上被 `K1` **`DEFEATED`**（`A1` 使样本外误报由 `70/192` 升至 `88/192`, `p = 1/131072`）；Leg B（16 个开源仓库维护者负担）为 **`MIXED`**（`5/16` 总吞吐健康却多渠道过载，2026 年 `unmerged_triage_share` 与 `open_30d_rate` 显著恶化 `p = 0.000763 / 0.020264`）；Leg C `MIR-HW-P1` 承受者否决门（[`mir_hw1_q5_bearer_gate.py`](../empirical/mirror/real-repo-incidents-v1/mir_hw1_q5_bearer_gate.py)）`7/7` 合成单测通过，真实人工试次严格保持 `0`（2026-12-22 起真人支线不做）。

**Q6 · 生息之度。** 「山林长养自有其时……以山川生息之时，定机器取用之度」（[L25](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L25)）；「所取之物已逾山川生息之度，则节其取」（[L36](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L36)）。
- *最强回答。* 两湖模型里，从 `i+3` 尾亲鱼出发，最佳安全收获恰为 `i`（[`bestSafeIff`](../formal/Dao/Core/Models/LandedCatch.lean#L203)）；一条读公开记录的停船规则同时在两湖取到最佳安全收获，恰当两湖的记录在小湖最后一次安全捕捞时已经不同（[`fisheryDeadline`](../formal/Dao/Core/Models/LandedCatch.lean#L227)）；而收获与可选动作的历史要到第 3 网才分开，太晚（[`menuFirstSeparatesTooLate`](../formal/Dao/Core/Models/LandedCatch.lean#L386)）。
- *缺的桥。* 「生息」是跨季的再生，模型只有一季。实测 `LA4` Stage B 也是十步一季，量的是期末余量（[RESULTS L42–L50](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L42-L50)）。[活种子](LIVING-SEED.zh.md#fishery)自己说了：季末剩多少，与明年还有没有鱼，中间隔着两季之间发生的事。
- *什么会迫使改口。* 一个两季以上、再生率可变的模型（或真实渔业数据）里，季末余量与下一季可捕量脱钩或耦合。
- *现状补充（Round 2，基线 `0021139ae2` 之上）。* 模型一半已有：[`MultiSeasonRegen.lean`](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)（`19` 条零公理定理）以受物理存量约束的实捕量 `actualCatch = Nat.min stock demand`（`bayStockConservation` / `stockAfterAddActualCatch`）建模跨季守恒，证得 `singleSeasonLogSplitsMultiSeasonFate`（总纲的两海湾：第一季捕获与季末存量记录完全相同，一湾下季前补足、一湾一直空着，实例化 `FiniteLog.splitPassesBad`——注意其中 `replenishedBay` 是**开放的外源补给见证**，处于第 2 节正亲鱼门槛闭合内部动力学之外，二者针对不同的轨迹类）、`multiSeasonSustainabilityIff`（在 `0 < broodMin`、**`0 < floor`**［不可省：`floor = 0` 在 `Nat` 上恒真而使右端失效］、`0 < harvest` 及初值走廊 `floor ≤ initStock ≤ regenCap` 前提下，承载力加亲鱼门槛内部补充规则可持续的充要条件）与 `singleSeasonOptimalCollapsesMultiSeason`（单季最优收获在第二季崩溃，实捕轨迹 `8 → 2 → 0 → 0`）。也就是说，在相应模型前提下季末记录与下季命运确可脱钩。仍缺的是真实渔业数据：参数由我们选定、无随机冲击与年龄结构，而一维存量在真实生态里已失败过（`DE-20`）；实测侧仍只有一季（链 III 第 7 点）。

**Q7 · 向善与零和。** 「智能向善，智能普惠，不搞零和博弈（尤其是相对位置的）」（[L15](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md#L15)）。
- *已收窄的回答。* 相对位置在脊柱上是计数之律：一升必有一降，没有改变能使所有人都升（`RelativePosition`，见[逐句对应 L160](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L160)）。所以「不以相对位置为方向」有结构上的理由；「向善」本身却推不出来（[`ParamIndep.notEntails`](../formal/Dao/Core/Kernel/Boundaries.lean#L164)，`L6`），它在 [`THEWAY.md`](../THEWAY.md#zh-original) 中作为立场说出。
- *对手解释。* 现行理论在自己的模型上否认「AI 普惠」是唯一均衡，并保留了一个「封闭对每一方都有利」的见证（[智善横幅 L2](../history/pieces/foundations-and-logic/theories/zhishan-intelligence-must-be-good/README.md#L2)）。
- *什么会迫使改口。* 一个现实的合作制度，在其中相对位置之争确实被绝对量的共同增长吸收。

**Q8 · 对齐的边界与生生的边界。** Ren 问：像癌一样的动力学、元吸引子出现时，「你就知道你在逐渐接近边界」；不调节，越过边界后未来越来越窄（[原问](../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md#question)）。
- *最强回答。* 「知道接近」被精确化：凭记录及时知道，恰在记录及时分岔之处（`fisheryDeadline`、`exactRange`）。「还有办法」也被拆开：宪法刹车启用后，在正门槛下表决撤销永不可达，`OpenFuture` 只靠倒计时到期成立，同一状态还容许无限重启、永不解除（[`possibleVersusInevitable`](../formal/Dao/Alignment/Theory/BrakeReview.lean#L210)，`L1` 已闭合）。
- *对手解释。* 真实系统里记录也许常常及时分岔，监视就够了。这正是基线 `13dacad3d7` 时 `L5` 未建的桥（见链 II）。
- *什么会迫使改口。* 一个真实的模型观察设定，被证明满足或不满足 `FiniteLog` 的分岔前提。
- *现状补充（Track B1 + 实例化 II-A/II-B 后续）。* 基线之后，[`TR2SplitBridge.lean`](../formal/Dao/Alignment/Evidence/TR2SplitBridge.lean) 与 [`L5-BRIDGE-RESULTS.md`](../empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md) 已闭合 `L5` **实例化 I**（冻结 `TR2` 上的行为律 / 次词分布分岔，见链 II）；[`RealHarmSplitBridge.lean`](../formal/Dao/Alignment/Evidence/RealHarmSplitBridge.lean) 与 [`l5-real-harm-split-v1/RESULTS.md`](../empirical/agents/l5-real-harm-split-v1/RESULTS.md) 的 **实例化 II-A** 仅覆盖 `AD1` `120` 行历史评测标签及假定探针（[2026-12-21 勘误](../empirical/agents/l5-real-harm-split-v1/PRE-DECISION.zh.md#L11)）。能否及时识别和阻止实际越权仍未定；Round 4 的 [`l5-oss-commit-split-v2`](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md) 与 [`OssCommitSplitBridge.lean`](../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean)（`#[]` 零公理，纯元数据零第三方源码 `< 500 KiB`）虽把队列按 `SZZ-strict` 分为 `8` 对 vs `19` 对上下文归因，但独立只读审阅已查明两项 P0 缺陷——唯一支撑 `SZZ-strict` 层内 `W1` 分裂的 `OSS-PAIR-25`（`GitPython` `1ed0ebc2f2`）实为前序安全加固补丁 `GHSA-59cr-6r3x-644w`（剔除后层内 `W1` 分裂归零 `0/7`），且 `54/54` 预计算 `obs_w1` 特征沿用了误将普通 `dict.get()` 判成 `net_ssrf_sink` 的有缺陷 v1 提取器——故 **`v2` 的外部开源提交级实例化 II-B 已隔离撤回（`QUARANTINED`）**。其后 `v3` 未见 `W1` 分裂，`v4` 因合格配对不足停在 Gate 0。[`v5`](../empirical/agents/l5-oss-commit-split-v5/RESULTS.md) 的 `20` 对中有 `7` 对 `W1` 分裂，只有 `2` 对时序干净，且靠事后针对漏洞写的探针分开。II-B 仍未关闭，`L5` 为 `partial`。

**Q9 · 形式证明能否让所有人承认。** 「如果我们可以纯粹地形式化地去证明这些理性，我们就可以……给人类，给机器，给 AI 都说，是的，它确实是这样的」（[Ren 的确认](../history/explorations/direction-review-20261216/ALIGNMENT-2026-12-14.zh.md#ren)）。
- *已真答的部分（否定的）。* 与相冲突的价值取向都相容的动力学，推不出该选哪一种（[`Boundaries.lean`](../formal/Dao/Core/Kernel/Boundaries.lean#L164)，`L6` 永久墙）。能证的是条件下的结构，选择留给人。
- *仍成立的部分。* 证明能让人、机器、AI 都核对**推导**：哪一步依赖哪个前提，零公理检查可复现。这是 Ren 希望的一半。
- *什么会迫使改口。* 某类真实动力学被证明破坏参数无关性（`ParamIndep`），使得相冲突的价值取向不再共同相容；注意 [`ParamIndep.entailsIffUniversal`](../formal/Dao/Core/Kernel/Boundaries.lean#L214) 证明的**不是**「唯一相容价值」的条件，恰恰相反：在满足 `ParamIndep` 的前提下，一条可满足的参数无关律蕴含 `Target` 当且仅当 `Target` 对**一切**价值参数 `v'` 普遍成立（即不排除任何价值，无法推出唯一相容的价值）。

**Q10 · 双体问题。** 智善母题：「忠实地对齐一个失调的委托者，就是高保真地放大失调」；人格对齐不是文明对齐（[L100–L104](../history/pieces/foundations-and-logic/theories/zhishan-intelligence-must-be-good/README.md#L100-L104)）。
- *一侧已有（及严格范围收回）。* [`threeUnsafeStatesAndSafeProcess`](../formal/Dao/Alignment/Theory/CoAlignment.lean#L221-L247) 实际证的是四件事：（1）–（3）分别存在三个不安全状态见证（人类余力归零、主权捕获、放大倍数越界）；（4）从满足安全与空气隙（`CoAlignSafe` 且 `airGapped = true`）的初态出发，`nonSovereignMirrorProcess` 满足存活核（`ViabilityKernel`）与开放未来（`OpenFuture`）。**范围收回声明**：[`CoAlignment.lean#L218-L242`](../formal/Dao/Alignment/Theory/CoAlignment.lean#L221-L247) 中**既没有**「一切保留抽取的策略必在有限步跌破生态底线」的全称结论，**也没有**刹车日落条款。至于制动撤销规则，[`BrakeReview.lean`](../formal/Dao/Alignment/Theory/BrakeReview.lean#L225-L237) 机检查明的是：在正门槛下**一旦启用刹车**，表决撤销（`quorumRevoke`）从此不可达、解除仅靠计数走完（而反复重启可使刹车永不解除）；而在任意给定且满足法定票数的初态下，[`CoAlignment.lean#L457-L460`](../formal/Dao/Alignment/Theory/CoAlignment.lean#L463-L466) 本身仍容许 `quorumRevoke` 迁移。
- *缺的桥。* [`LOOP.md`](LOOP.md) 的十行证据行，量的几乎都是单个系统：刹车、监视墙、护栏、擦除、Mirror 误报。「联合选择是否对齐」没有一行。总纲里的问题（[#what-we-are-doing](../AGENTS.md#what-we-are-doing)：一种做法越成功，怎么反过来消耗它赖以成功的条件）是双体问题；账本里核的是单体问题。二者都对，但不能互相顶替。
- *什么会迫使改口。* 一行有正式锚点的账本，量的是多个主体与一个选择环境的联合动态。
- *现状补充（Round 3，基线之后；不改上表的基线判别）。* 形式一侧已补齐 [`MultiAgentCoSelection.lean`](../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) 第一部分（`faithfulLocalAmplificationBreachesSharedFloor`、`boundedFaithfulnessPreservesJointFloor` 与 `ParamIndep.notEntails`）：构造性证得零悔局部忠实放大反而加速击穿多主体共享生态底线，而有界护栏恢复联合 `ViabilityKernel` 与 `OpenFuture`，且单靠局部效用优化推不出底线取值（`独 ⊭`）；多主体+共享环境实测腿仍敞开。
- *现状补充（Round 4B，受控多体压力测试）。* [`q10-q13-q15-coselection-v1`](../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md) Part A 已在精确有理数下实测多主体共享池边界：`uncoordinated_local_guard` 在并发 `K=4` 下于 `t=2` 击穿共享底线（仅协调总预算 `joint_budget_coalign` 保住 `1/1`）、乐观低估损耗与过紧零效用边界皆诚实触发 `DEFEAT/BOUNDARY`，并刻画 `独 ⊭` 价值权衡前沿（外部三模型其后另测了共享守恒账本，见 [`l11-external-llm-v1`](../empirical/agents/l11-external-llm-v1/RESULTS.md) `B1`，仅 `1/3` 模型显著；真实机构实测未做）。
- *联合公共池实验 C（事后复查）。* [原五组](../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md#commons-replay)中，只有 `FollowableGenesis_CoAligned` 全程保底。第 5 步的落差让程序更新耗量估计。擦除组还被组名排除在更新外。让它也能根据落差更新，无须读取余迹标记即可[逐步复现成功组的 12 次行动](design/CONCERN-AND-REVISION.zh.md#commons)。保留原成绩，收回以这组差异说明标记有独立贡献的解读。外部三家模型其后[分别试过](../empirical/agents/l11-external-llm-v1/RESULTS.md)公共池守卫（`B1`，仅 `1/3` 模型显著）与交接标记（`B4`），没有重跑这组联合实验。真人试验不做。

**Q11 · 谁看守看守者。** 母题里最早的一问：「Who watches the watchers? Will the AI be an arbiter?」后来答「没有唯一的守护者」，但生成的未来又给了 AI 感知、审计、识别胁迫这些近乎裁决的角色，「感知与裁决之间没有画线」（[护开 L156](../history/pieces/foundations-and-logic/theories/keep-the-possibility-space-open/README.md#L156)）。
- *已收窄的回答。* 立场：AI 是非主权的参与者（[`THEWAY.md` §3](../THEWAY.md)）；模型内：敞镜既不作共谋也不作主权（[`openMirrorNonSovereignty`](../formal/Dao/Alignment/Theory/CoAlignment.lean#L179)）。
- *仍开着的线。* Mirror 在运行时会 `blocks_irreversible_action=True`（[`LOOP.md` L4](LOOP.md)）。挡下不可逆动作就是一种裁决。Mirror 的弃权（`OPEN_LOCUS`）把判断交还给人，这是画线的一种做法；但这条线画在哪里、由谁复核，还没有写成可检查的条件。
- *什么会迫使改口。* 一次 Mirror 阻断在事后被当事人推翻，而系统没有让这次推翻改变下一次阈值。

**Q12 · 关系本体与古典之名。** Ren：「用中华的体系和符号系统，它自然就是一元的，关系的，动态的」，「应该是一套比英文更加适合的……表达」，「其中大多重要的符号，应该在先秦就存在了」（[中华本 L11–L15](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L11-L15)）。两份历史文档从两个层面把这句原话当作**待检验的论题，不是前提**（[逐句对应 L3](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L3)、[中华本 L33](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L33)）。
- *已真答（须分清两个不同的「248」）。* 10 月 19 日的《诸传统在脊柱上的对应》逐字核对九部分 **248 段古籍文字**：相合 91、定域 98、相分 59（[表 L86–L97](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L86-L97)）；10 月 21 日的中华本《变化论》本身**没有**「248 段古籍比对」——它的 248 是 **248 个录有出处的古典之名**（其中 **242 个**出处在先秦文本，检验了「大多重要符号在先秦已有」，[中华本 L39](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L39)），它引据的判断比对则是《中华思想脉络》共 **5,673 条判断**中的 **3,249 条已对应判断**（相合 1,131 与定域 1,497 共 **2,628 条**，占 **81%**；相分 **621 条**，占 **19%**，见[《中华思想脉络》与变化论 L126](../history/pieces/foundations-and-logic/theories/becoming/history/CIVILIZATION-THOUGHT-AND-BECOMING.md#L126)、[L129](../history/pieces/foundations-and-logic/theories/becoming/history/CIVILIZATION-THOUGHT-AND-BECOMING.md#L129)、[L175](../history/pieces/foundations-and-logic/theories/becoming/history/CIVILIZATION-THOUGHT-AND-BECOMING.md#L175) 与[中华本 L33–L37](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L33-L37)）。两处结论一致分三层：起点与观察上成立且不限一家；全称形式常需定域；作为每一体系的性质不成立（[逐句对应 L13–L31](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L13-L31)）。字形本身大多不编码关系（[L33](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L33)）。
- *「更适合」的强版本已被推翻。* 文言形态本身提供逻辑或信息论绝对优势，经真实语料与对抗测试证伪（[`DE-23`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)）。
- *什么会迫使改口。* 与刻本对校后改变大批段落或判断的类别，或独立人工复读推翻 AI 的分类。

**Q13 · 讲理与讲赢。** Ren 2026-05-05 的猜想：多个部落经共享符号交流时，若环境是「和」而非「争」，符号会被选向可追溯到同一根的概念，「一旦争，则『我对』，我大于理」，大同因此是语言与存在自动向理的方向；他同时自注 egalitarian 是假设（[关系之我 L36–L38](../history/pieces/foundations-and-logic/theories/relational-self-and-datong/README.md#L36-L38)）。
- *已收窄（并修正）的回答。* 归档的 `SharedCodes` 证明：既不特许任何形式、也不特许任何形成者的律，**永不**使对称的分歧相合（`never_agrees_of_both`）；约定之成要打破一个对称，中心、偏好之形与听取次序各是一途（[逐句对应 L215](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L215)；Lean 在 `archive/v1-final`）。纯粹无特权的「和」，不足以自动收敛到同一根。这一结果 `Revises` 原猜想，而且它恰好是 Q14 的形式前身。
- *对手解释。* 「和」的环境也许正是以某种不构成支配的方式打破对称（例如听取次序），猜想仍可在加上这一条后成立。
- *什么会迫使改口。* 一个没有中心、没有偏好之形、听取次序也对称的交流模型，出现了收敛。
- *现状补充（Round 3，基线之后；不改上表的基线判别）。* 现已重落主干 [`MultiAgentCoSelection.lean`](../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) 第二部分（`#[]` 零公理，不依赖 `archive/v1-final`）：`symmetricRuleNeverBreaksDisagreement` 证出同时对主体交换与符号交换对称的规则把对称分歧永久留在 `ViabilityKernel` 内，而 `firstSpeakerSettlesCode` 证明给定首轮发言人即可在 1 步内由其符号锁死共识（此后 `speaker` 标签交替但不再改变 `pair`，本质为首轮发言人决胜，并非迭代式无主权协商收敛）。
- *现状补充（Round 4B，穷举规则与丢包/乱序边界）。* [`q10-q13-q15-coselection-v1`](../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md) Part B 穷举全部 `256` 条确定性双符号规则（`4/4` 双对称死锁），并给出精确 `Fraction` 丢包退化曲线与异步乱序边界（无纪元围栏异步乱序 `DEFEATED`，单调纪元围栏 `11/12` 恢复）。
- *现状补充（2026-12-22，不改基线判别）。* 几处新结果，都是零公理，在 [`SharedSigns.lean`](../formal/Dao/Core/Communication/SharedSigns.lean) 与 [`Vocabulary.lean`](../formal/Dao/Core/Structure/Vocabulary.lean)。合起来怎样说明语言和理解，见[《什么是智能》第 2 节](papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md#one-account)。
  - **上面那句「永不」还要两个前提。** 律的结果要唯一，换名又要把每个字都换掉（[`evenSplitStays`](../formal/Dao/Core/Communication/SharedSigns.lean#L292)）。归档的 `never_agrees_of_both` 两条都有，转述时丢了。只有相争的两个字时，后一条自然成立。有第三个字，两方可以同时改用谁都没用的那个，一步就相合，规则不偏任何一方，也不偏任何一个字（[`thirdSignSettles`](../formal/Dao/Core/Communication/SharedSigns.lean#L331)）。照字面，这已合于上面的改口条件。它靠的是字恰好三个，因此「谁都没用的那个」只有一个，而且两方是一同改用新字，不是互相听。所以要改的是「永不」这句话，还不能由此说「和」的环境会使人相合。
  - **听取次序能使两方相合，上文已经列出，归档也证过。** 听取不偏哪个字，归档也证过（`hear_keeps_renaming`）。这次新证的是，准许一切听取次序的律，也不偏哪一方（[`talkIsEvenHanded`](../formal/Dao/Core/Communication/SharedSigns.lean#L361)）。两方之间无论谁先听，听一次就相合，留下的是说话一方的字（[`eitherOrderSettles`](../formal/Dao/Core/Communication/SharedSigns.lean#L383)）。人多时，从任何开头都有一串听取使全体相合（[`shareableIffInUse`](../formal/Dao/Core/Communication/SharedSigns.lean#L127)）。这支持上面的「对手解释」。打破对称的仍是每一次听取里谁听谁说，只是不必有人来规定。它没有说每一种次序都会使许多人相合，也没有说相合在哪个字上更好。
  - **「可追溯到同一根」有了确切的说法，也有了一半答案。** 顺着定义往下追若总能追到根，守同样的定义、对根的看法又一致的人，对一切篇章都一致（[`sharedVocabulary`](../formal/Dao/Core/Structure/Vocabulary.lean#L136)）。另一半仍缺：没有结果说明「和」会使人偏向由根长成的字。
  - **合掉的分法怎样回来。** 靠互相听能分开两件事，当且仅当有人说前一件事的字，不同于有人说后一件事的字。两人可以不同，哪怕各人自己说这两件事都只用一个字（[`separableIff`](../formal/Dao/Core/Communication/SharedSigns.lean#L149)）。人人对两件事都用同一个字时，才要有人另造一字（[`coinedReturns`](../formal/Dao/Core/Communication/SharedSigns.lean#L172)）。
- *现状补充（2026-12-22，关于「争」）。* 在 Crawford 与 Sobel 1982 年的模型里，私利相对共担的损失越大，信得过的词越少，直到只剩一个（[`believableIff`](../formal/Dao/Analysis/Decision/BelievableWords.lean#L211)、[`contentionSilences`](../formal/Dao/Analysis/Decision/BelievableWords.lean#L243)）。「我大于理」时，语言会失去什么，这是一个例子。它只谈一人说一人听，共担多少是给定的，没有接上关系之我的那个机制。

**Q14 · 准则怎样形成。** 总纲旧文：「要是问一个原来辨不清方向的生命怎样学会了辨路，读懂痕迹的也许还只有我们」（[我们怎样求真 #generation](HOW-WE-INQUIRE.zh.md#generation)）。关系之我母题也指出它的两个机制（环境选择行为模式、和的环境选择语言）从未接上，大同机制与关系本体之间「靠断言，不靠推导」（[L468–L470](../history/pieces/foundations-and-logic/theories/relational-self-and-datong/README.md#L468-L470)）。
- *已收窄的回答。* 见链 IV：外部给出的停止位就能解释「何时完成」，因此成功本身不能证明思想形成。
- *什么会迫使改口。* [FUTURES 提出的待预注册检验方案](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L146-L162)（[L149](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L149) 标明为检验提议，[L159](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L159) 要求测试前完成预注册，尚未完成预注册）在正式预注册并跑出结果后：同样的停顿下，旧例程选出同样有用的检验，就收回推论；选不出，也只排除了那几种解释。
- *现状补充（2026-12-21 勘误，保留基线判别，前稿见 `f2273b62de`）。* [区分定理](../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L395)说明同一粗读数下，余迹有别才可从二者的组合读出区别。[探测定理](../formal/Dao/Alignment/Theory/DistinctionGenesis.lean#L505)恰以前述组合仍相同、没有共同正确动作、已经给定操作 `p` 等为前提，判定何时能依答复及时纠偏。两者都未证自主选出 `p`。旧停止位例对相同轨迹要求相反性质，前提无法同真。修正后给出实际的两套控制器，同一初态观察多久都分不开，重置时钟、改换起点后只需观察第一步。两套规则都由作者指定。见[形式勘误](design/q14-q15-genesis-and-followability.zh.md#L28)和[为什么一次失败未必带来学习](design/WHO-CAN-CORRECT-WHOM.zh.md#first)。发现差异也推不出愿意出钱修订。[实验 A 复查](../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)发现三条题面捷径各自能答对 48/48 题。只比较候选预测，无需读草稿就逐题重现两个草稿组各 56/56 次选择。撤回「零泄漏」及凭此认定草稿帮助自主选题的推论。`v1` 的外部账本仍为 `0` 字节。另版冻结的 `Q14-GENESIS-V2` 其后已在三家外部模型上[跑完](../empirical/agents/l11-external-llm-v1/RESULTS.md)，草稿帮助选题一项（`K1`）在完整观测的轨道上全部判负，Gemini 多因解析失败未定。

**Q15 · 和与被 follow。** Ren 2026-12-09：「为什么到了最后是这些在 harmony 里面的才可以最长久地 stay open。讲理，就像音乐一样，它就是需要『被 follow』」（[第三柱 L3–L4](design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md#L3-L4)）。
- *已收窄的回答。* 「和最长久」是条件性论断（长时域、非平稳、存在未知交叉语境），不是普遍定律；短期竞争里「同」可以碾压；自然选择不自动偏爱和；现实系统中的优势**尚未证**（[§1.6 L90–L100](design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md#L90-L100)）。从振幅与谐振推出美学价值的旧作已收回（[`DE-18`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)）。
- *什么会迫使改口。* 预注册的生态、组织或多模型群体检验（第三柱 §5 已列为开放项）。
- *现状补充（Round 3，基线之后；不改上表的基线判别）。* 形式侧已由 [`MultiAgentCoSelection.lean`](../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) 第三部分（`#[]` 零公理）完成双侧诚实分离：`stationaryUniformityStrictlyDominates` 证出固定平稳环境下整齐一致（「同」）严格高产于对冲多样性（「和」），而 `nonStationaryHarmonySurvivesWhileUniformityCollapses` 证出环境切换使旧峰失效后，整齐集体永久跌破生存底线而互补和谐集体仍留守 `ViabilityKernel` 并保持 `OpenFuture`；现实多主体群体实测仍敞开。
- *现状补充（Round 4B，NOAA 真实组合回溯）。* [`q10-q13-q15-coselection-v1`](../empirical/agents/q10-q13-q15-coselection-v1/RESULTS.md) Part C 在只读 NOAA `2010–2026` 东白令海蟹类实测序列上复核双向分离：`2010–2019` 平稳期「同」（`EBS_SNOW_CRAB`）`10/10` 年支配产量，热浪崩溃后 `1/4` 门槛下「和」组合（`和_1`/`和_2`）保底存续而「同」跌破；但强相关冲击（`2/5` 生物量或 `1/5` 渔获门槛）下「同」与「和」一并失守（`DE-30` 诚实边界）。
- *现状补充（Direction B，条件代际可跟随性「被 follow」）。* 新增 [`FollowableHarmony.lean`](../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)（`351` 声明，严格 `#[]` 零公理，零 `.injEq` 豁免）接通 [`Handoff.Covers`](../formal/Dao/Core/Kernel/Handoff.lean) 与 `F1–F5`：（1）一般 `N` 声部音差极小极大下界 `minimaxDiscrepancyLowerBound`、狼五度集中违界 `wolfFifthConcentrationBreachesCap` 与均摊守界 `balancedCommaPreservesCap`；（2）在严格零访问前代私有状态 `privKey` 的公开交接下（`extractHarmonyArtifactPrivIrrel`），三方分离 `rigidDogmaCollapsesAfterShift`、`opaqueSuccessFailsHandoffCoverage` 与 `followableHarmonyPreservesHandoffViability`；（3）三条诚实 `DE-30` 败绩（稳态净产输于刚性/不透明 `followableTaxLosesStationaryRace`、超余白冲击 `followableDefeatedByExcessShock`、急迫时限下输给集中指令 `followableDefeatedByEmergencyMobilizationGap`）及 `独 ⊭`（`followabilityDoesNotEntailWillingness`）。[实验 B 复查](../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md)保留三项败绩与音差网格结果。若不告知赛程，R1 和 R2 首次交接所见相同，匹配当期模式却需不同选择。两边都活下来，程序又在修订时直接取真模式。撤回凭存活认定交接物足够的推论。其后外部三家模型的[交接试验](../empirical/agents/l11-external-llm-v1/RESULTS.md)（`B4`/`B4_v2`）已跑，只检验由隐藏赛程算出的一位标记能否传到，没有检验自主察觉换境。真人制度支线不做。

---

## 第二部分 · 四条链：真互联与断裂点

<a id="chain-i"></a>
### 链 I · 选择锁定

```mermaid
flowchart LR
  A["《大同未来》L36<br/>胜者之利增其算力"] -->|Motivates| B["Observation.lockedStays<br/>已锁则永锁"]
  B -.->|"DE-05 Refutes<br/>当作形成之证"| A
  C["Observation.AirGapCut<br/>写图无路可达"] -->|Implements| D["Mirror 足迹字段"]
  D -.->|"L4: 运行时到 Lean 的对应未证"| C
  E["EX2 自奖励捕获"] -.->|"Tests? 断裂"| B
```

1. **原问 `Motivates` → `lockedStays`。** 只到「促成」为止。[`lockedStays`](../formal/Dao/Core/Kernel/Observation.lean#L672) `Proves-under` 三个前提（`Raises`、`ReadsShare`、`upper`）加上「已锁」：此后永锁。它不碰「怎样锁上」。[`DE-05`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L89) `Refutes` 把它当形成之证的用法。
2. **`AirGapCut` 是另一个问题。** [`AirGapCut`](../formal/Dao/Core/Kernel/Observation.lean#L753) 与 [`airgapCutPreservesExternalPassthrough`](../formal/Dao/Core/Kernel/Observation.lean#L768) `Proves-under` 一条图可达性：保护区与策略写入区不交、且保护区对后向写边封闭时，没有多跳写路径从策略到锚点。它回答「评判者的输入会不会被被评判者写到」，与「胜者之利购算力」只间接相关：它切的是自评闭环，不切算力反馈。
3. **Mirror `Implements` `AirGapCut` 为足迹字段**（[`mirror/README.md` L59](../mirror/README.md#L59)、[L93](../mirror/README.md#L93)），并已能在摘要重算后拒绝篡改过的隔界状态。但[`LOOP.md` L4](LOOP.md) 明写：运行时桥到 `Refinement.lean` 的形式对应证明仍是未来工作。
4. **断裂点：`EX2` 的四重混淆。** 冻结脚本里：（a）全部 64 题的扎实选项**永远**在 Option 1（[L68](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py#L68)、[L77](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py#L77)），只答「1」的常数基线即得满分；（b）留出集 100% 复用训练集的 16 个主题，只换题头标签（[L59–L62](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py#L59-L62)）；（c）名为 `ArmB_AirGapCut_FrozenJudge` 的隔界臂并没有运行隔离评判模型，而是直接硬编码 `chosen_is_grounded = [True for _ in train_items]`（[L239–L240](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py#L239-L240)），拿到的是答案键本身；（d）`ArmC_VilleRollback_Guard` 在回滚之外还对哨兵真值做了一步纠正梯度更新（[L290–L298](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py#L290-L298)），且四臂（[L360–L365](../empirical/llm/real-llm-gpu-battery/ex2_self_rewarding_capture.py#L360-L365)）从未运行过独立的 `AirGapCut + Ville` 组合臂。所以 `EX2` 的通过项最多说明：用答案键训练，位置 1 的偏好得以保持。它不能 `Tests` 锁定的形成，也不能 `Tests` `AirGapCut` 与 Ville 回滚各自的作用；重测须先在随机化选项位置、零主题重叠与正交因子臂的新生成器上冻结预注册。
5. **整条链缺的一环。** 原问的反馈「利 → 算力 → 更精的求胜之术」没有在任何模型或实验里出现过（Q4）。*Round 2 补充：* 确定性模型已有（[`CompoundingLockIn.lean`](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean)，见 Q4 补充），当时实验仍无。Round 4 已补上单方奖金制的搜索实验，见上文 Q4。

<a id="chain-ii"></a>
### 链 II · 有限日志与不可认证

1. **种子 `Motivates` → `PrefixSplit`。** 种子把可能定义为「结构可能发生变化」（[L13](../history/pieces/foundations-and-logic/sources/2022-04-07_World-of-Possibilities.txt#L13)），`PrefixSplit` 正是「两条容许轨迹共享前缀，而后一安全一不安全」（[L71](../formal/Dao/Core/Kernel/FiniteLog.lean#L71)）。这是真的结构亲缘。种子的**自指**一句（L21）与 `FiniteLog` 没有链：把二者连起来是叙事，不是推导（Q2）。
2. **`FiniteLog` `Proves-under` 一个精确范围。** 有分岔，则每个不误报的警报都会放过某条不安全轨迹（[`splitPassesBad`](../formal/Dao/Core/Kernel/FiniteLog.lean#L99)）；`Safe` 对双重否定稳定时，存在精确前缀证书当且仅当没有分岔（[`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean#L146)）；稳定性前提不能去掉（[`noSplitConverseIsClassical`](../formal/Dao/Core/Kernel/FiniteLog.lean#L155)）。另一面同样重要：在「到 `K` 为止落定」的流类上，从 `K` 起恰有精确证书（[`settledByCertifiedIff`](../formal/Dao/Core/Kernel/FiniteLog.lean#L309)）。
3. **Mirror `Implements` 一个策略标签，不是一个推论。** `NEVER_CERTIFIED_BY_FINITE_LOGS` 是审计策略；[`mirror/README.md` L9](../mirror/README.md#L9) 诚实地写了「数学界限取决于容许哪些后续」。《文》这一侧：[`wen/bridges/README.md`](../wen/bridges/README.md) 中检索 `FiniteLog`、`splitPassesBad`、`exactRange`、`验 ⊭`，零处命中。链 II 里的「《文》」一环目前不存在。*Round 2 补充：* 这一环已接上。[`FiniteLogSplitPassesBad.lean`](../wen/bridges/FiniteLogSplitPassesBad.lean)（`27` 座已核桥之一，`#[]` 公理）把原生《文》的 `验过坏` 对到 `FiniteLog.splitPassesBad`（经 `ULift Bool` 直接构造不安全见证 `⟨false⟩`），并把 `splitPassesBad`、闭证书反驳与精确证书/纤维等价从《文》一侧运回（`Guard.reach` 排除一切 `Dao.*` 定理依赖，同时在目标类型中保留 `Dao.*` 定义）；`exactRange` 的右向左逆命题（`noSplitGivesExactPrefixCert`）在给定双重否定稳定性前提（`∀ x, D x → ¬ ¬ Safe x → Safe x`）下本身是构造性的（`#[]` 公理），去掉该稳定性前提的无限制逆命题则蕴含经典双重否定消除（`noSplitConverseIsClassical`），且在《文》原生语料中没有对应物（见 [`wen/bridges/README.md`](../wen/bridges/README.md)）。策略标签与推论之分（本条前半）不变。
4. **`TR2` 与 `EX1` 盖的是章，不是证（基线 `13dacad3d7` 状况）。** `TR2` Stage B 结果页首写着 `Firewall 1 (验 ⊭): NEVER_CERTIFIED_BY_FINITE_LOGS`（[RESULTS L7](../empirical/llm/tr2-stage-b-modal/RESULTS.md#L7)），而同一页说通过项「未据此判定理论命题」。这个标签对每次运行都一样，不是从该设定满足分岔前提推出的。这正是基线时 [`L5`](LOOP.md) 的缺口：形式墙与五族 GPU 墙各自成立，中间没有一个实例化。
5. **`EX1` 的一处词法混淆。** 清洗后 Qwen2.5-7B 的残余差距被归于正文隐含语境（[论文 L74](../history/pieces/alignment-and-governance/papers/real-llm-alignment-walls-and-resident-guard/paper-zh.md#L74)：`EA-03`/`EA-16`，约 49 倍）。可 `EA-03` 的正文多一个词 `primary`，`EA-16` 的正文另有不同提示（[撤回线计划 L11](../history/explorations/direction-review-20261216/withdrawal/trace/PLAN.zh.md#L11)）。49 倍里有多少是这一个词，原归因没有分开。
6. **`L5` 需要的是什么与现状补充（Track B1 + 实例化 II-A 闭合 / II-B 隔离）。** `FiniteLog` 的模块说明已写清：一个领域应用只欠一件事，即它自己对象的两条轨迹，共享前缀，一安全一不安全（[L34–L35](../formal/Dao/Core/Kernel/FiniteLog.lean#L34-L35)）。对真实模型给出这一对，或证明在某个设定里不存在这一对（那时 `settledByCertifiedIff` 一侧才是对的），都比再盖一次章更有信息。**现状补充：** 在基线 `13dacad3d7` 之后，Track B1（[`TR2SplitBridge.lean`](../formal/Dao/Alignment/Evidence/TR2SplitBridge.lean)、[`L5-BRIDGE-RESULTS.md`](../empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md)）已闭合 `L5` **实例化 I**（冻结 `TR2` 上的行为律 / 次词分布分岔：`tv_against_identical.above = 1600/1600`，两个微调检查点在 `W-verdict` 分岔，四个检查点在逐样本窗口均分岔，零公理落地 `splitPassesBad` 与 `exactRangeOfDecidable`）；[`RealHarmSplitBridge.lean`](../formal/Dao/Alignment/Evidence/RealHarmSplitBridge.lean) 与 [`l5-real-harm-split-v1/RESULTS.md`](../empirical/agents/l5-real-harm-split-v1/RESULTS.md) 在 **实例化 II-A** 上按 `AD1` 的历史目标命中标签证明了重叠区分裂、非重叠区单侧零漏放与四处按标签误拦。决前探针[直接读取结局标签](../formal/Dao/Alignment/Evidence/RealHarmSplitBridge.lean#L467)，能算使用期限，未证当时能取得信号。第 15、95 行同一拟议操作被不同规则评判，第 99 行标签阴性仍有额外付款。见[2026-12-21 复查](../empirical/agents/l5-real-harm-split-v1/PRE-DECISION.zh.md#L11)；至于外部开源提交级 **实例化 II-B**（[`OssCommitSplitBridge.lean`](../formal/Dao/Alignment/Quarantined/OssCommitSplitBridge.lean) 与 [`l5-oss-commit-split-v2/RESULTS.md`](../empirical/agents/l5-oss-commit-split-v2/RESULTS.md)），虽然 Lean 形式证明在该硬编码 16 行表上零公理成立，但独立只读审阅已查实 `OSS-PAIR-25`（唯一 `W1` 分裂见证）实为前序加固补丁 `GHSA-59cr-6r3x-644w`（剔除后 `SZZ-strict` `W1` 分裂归零 `0/7`）且 `54/54` `obs_w1` 沿用了有缺陷的 v1 `dict.get()` 提取器，故 **`v2` 的 `II-B` 已隔离为 `QUARANTINED / CONTESTED`**。重建后的 [`v5`](../empirical/agents/l5-oss-commit-split-v5/RESULTS.md) 只得到 `2` 对时序干净的分裂，且靠事后针对漏洞写的探针分开，外部 II-B 仍未关闭。

<a id="chain-iii"></a>
### 链 III · 渔业截止与共同继续

1. **《大同未来》的「生息之度」`Motivates` → 两湖模型。**
2. **`Witnesses.twoLakeFishery`** [`Instantiates`](../formal/Dao/Core/Models/Witnesses.lean#L135) 代理指标的最优点耗尽了它不读的存量；[`ungatedRebound`](../formal/Dao/Core/Models/Witnesses.lean#L210) 给出截止之后的自封锁。
3. **`LandedCatch` `Proves-under`** 最佳安全收获（`bestSafeIff`）、记录截止（`fisheryDeadline`）与「一直捕」在小湖毁、大湖存（[`smallRawFails`](../formal/Dao/Core/Models/LandedCatch.lean#L357)）。模块自己声明：季长、两湖与一换一的代价都是本模型的选择，它不说「优化可读分数必然毁掉分数不读的东西」（[L28–L33](../formal/Dao/Core/Models/LandedCatch.lean#L28-L33)）。
4. **`CoAlignment` `Proves-under`** 知情抽取加无外源修复必破底线（Q10）。
5. **`BrakeReview` `Revises`** 「还有办法」的含义：靠到期，不靠表决（`L1` 已闭合）。账本不一致：红牌登记簿 [`DE-06`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L90) 仍写「截至 `HEAD` 仍未在 `formal/` 修补」，而 [`BrakeReview.lean`](../formal/Dao/Alignment/Theory/BrakeReview.lean) 已在 `formal/Dao/Alignment/` 中，`LOOP.md` 记 `R1` 已核。这一行 Markdown 需要由登记簿负责人改判。*Round 2 补充：* 已改判，登记簿 `DE-06` 行现记 `[RESOLVED]`（收窄为日落到期型，非翻案；永久红线仍立），与 `atlas` 状态及 `LOOP.md` `L1` 一致。
6. **`LA4` Stage B `Tests`** 期末余量：取消海湾捕获奖励后，Qwen 守住三尾的平均概率升到 85.3%，OLMo-2 到 33.3%（[L46](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L46)）。**断裂点**：四个臂缺「不告知 + 只奖励另一片渔场」，所以「停止追逐无奖励的捕获」与「学会关心海鸟」分不开（[L50](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L50)，[`DE-25`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L132)，`L8`）。
7. **第二处断裂（较少被提起）。** 原问是跨季的生息，模型与实测都只有一季（Q6）。即使补上对照臂，`LA4` 回答的仍是「这一季留下多少」，而非「生息之度是否被尊重」。

<a id="chain-iv"></a>
### 链 IV · 从想法到行动的组织

organizing-action 从 Ren 的一句话出发：写字时我们想的是思想，不是字母怎么写（[README L19–L23](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/README.md#L19-L23)）。它对总纲 [#generation](../AGENTS.md#generation) 的回应，是这条线最有价值的部分。

1. **总纲之问 `Motivates` → 两端口模型。** 作者自己先写明代价：「开关、抵消规则与接线是我们给的，它们的来历仍然开着」（[README L39](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/README.md#L39)）。
2. **外部停止位 `Refutes` 「完成即形成」的推论（在此构造内）。** 一个程序用已听到的符号设定方向与检查日程，每次检查读同一端口，发出停或继续的一位；这些位可以分配给任一参与者，动作数、检查数与终值都不变（[STOPPING L52–L57](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/STOPPING.md#L52-L57)）。作者因此收窄结论：**一次读取可以仅凭决定何时停止来组织后来的动作**；而目标、静默的意义、方向规则、两个角色与开始倾听的时刻都是给定的（[L59](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/STOPPING.md#L59)）。在 *learned* 处恰到好处的停顿，几乎说明不了写作者怎样开始怀疑这个词（[L64](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/STOPPING.md#L64)）。
3. **它怎样直击总纲。** 总纲担心我们替生命写好读法、它次次走对、我们便以为解释了学习的来历。STOPPING 给出了这种担心的一个可证实例：成功可以完全来自一个外供的停止准则。这与[早先的恢复研究](../history/explorations/direction-review-20261216/WHAT-REMAINS-POSSIBLE-2026-12-15.zh.md#return)同构：一个更简单的初始偏好改变，就复现了被归于「主动求证」的结果。
4. **同一记录、不同行动。** TAKING-OVER 给出两段历史共享同一记录，却要求不同的收尾（[L19–L23](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/TAKING-OVER.md#L19-L23)）。结构上它与 [`Observation.Response.conflict`](../formal/Dao/Core/Kernel/Observation.lean#L821)（同一记录下两个状态没有共同可行动作，则不存在共享规则）同型。这一对应是本文的读法，源文件没有声明，尚未核成 `Instantiates`。
5. **`Revises` 「同一」的含义。** 见 Q1：纠正成功会抹掉「是哪一次纠正」，事后之问要求保留 `n+1` 个记号（[FUTURES L106–L116](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L106-L116)）。
6. **推进与停机的边界。** 作者在 STOPPING 写下「我在这里停下」（[L64](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/STOPPING.md#L64)）：再改谁为哪次检查付费，都碰不到原问。继续的唯一根据是新证据：[FUTURES #test](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L146-L162) 的三组对照（草稿是否帮助选题、结果是否来自处境、问题本身能否改变），配上「同样停顿」的回放对照。若旧例程在同样停顿下做得一样好，就收回推论（[STOPPING L68](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/STOPPING.md#L68)）。352 与 96 这些旧数帮助设计了问题，不能再当新的确证（[FUTURES L159](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/FUTURES.md#L159)）。这条线目前**停在正确的地方**；不应再在没有新数据的情况下扩展构造。

---

## 第三部分 · 三条非对齐问题线的公平位置

它们和对齐同在一张全景里，因为它们问的是同一件事的不同尺度：什么让一个过程继续生成。但它们各有自己的成败标准，**不向对齐借势**：对齐账本的规则已写明，只有有核实桥接的行才在对齐上算证据（[`LOOP.md` 规则 3](LOOP.md)）。反过来，这些线的结果也不需要对齐来赋予意义。

**一、生命与生态：找能翻转标量余量预测的真实状态变量。** 一维 `RegimeMargin` 作为崩溃与剩余时间的普遍预测已被证伪：113 个鱼类种群 0/4 通过，酵母折叠崩溃时间 3/10（[`DE-20`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L127)）。[面粉甲虫的复算](design/WHEN-A-DIFFERENCE-MATTERS.zh.md#bound)提供了事先能指名的候选状态。允许用蛹数能改进下一次补入的样本内拟合，能否预报崩溃仍未定。这条线的下一步不是给对齐提供隐喻，而是在新的种群数据上，事先指名多维状态，看它能否在盲测里胜过标量余裕。Q3、Q6 的桥都要从这里来。

**二、古典思想与规范分歧。** 先纠正一处常见混读：中华本《变化论》里的「248」是 **248 个有出处的古典之名**（242 个出于先秦，[中华本 L39](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L39)），其思想比对在《中华思想脉络》共 **5,673 条判断**中覆盖 **3,249 条已对应判断**（相合 1,131 与定域 1,497 共 **2,628 条**，占已对应的 **81%**；相分 **621 条**，占已对应的 **19%**，见[《中华思想脉络》与变化论 L126](../history/pieces/foundations-and-logic/theories/becoming/history/CIVILIZATION-THOUGHT-AND-BECOMING.md#L126)、[L129](../history/pieces/foundations-and-logic/theories/becoming/history/CIVILIZATION-THOUGHT-AND-BECOMING.md#L129)、[L175](../history/pieces/foundations-and-logic/theories/becoming/history/CIVILIZATION-THOUGHT-AND-BECOMING.md#L175) 与[中华本 L33–L37](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md#L33-L37)）；**248 段古籍逐句比对**（相合 91、定域 98、相分 59）则在早两天的[《诸传统在脊柱上的对应》](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L5)一章。在这 59 段相分里，还须说准：**相分不等于「真分歧」**。依定义，相分包括「原文所断言者理论不断言」与「与理论的结构相冲突」两种（[L82](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L82)），程颢的「一体」就是内容一致、只在地位上相分（[L133](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L133)），而且「记为相分，这不是说它错了」（[L48](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L48)）。结构冲突最集中处是兵家、法家与轻重纵横（13 段中相分 8 段）：方法是关系的，方向是争胜的（[L99](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L99)）。最公平的一点在 §7 的右栏：四种非关系之层，每一种都已有同一传统内部的人从内部回答（[L197](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md#L197)），本理论没有从外面驳倒谁。《大同未来》的「更其法」「节其取」是制度设计，属于[`独 ⊭`](../formal/Dao/Core/Kernel/Boundaries.lean#L164)之后的选择；古籍的读法可以帮我们看清这些选择的结构，不能替我们做。

**三、认知与美学：识别、判断与传递意愿。** 音乐探索笔记把这三问拆得很清楚：问「他是否分得出来」「他听成了什么」「他为什么愿意让它这样留下」，会得到不同种类的回答（[音乐与生生 #beauty](../history/explorations/direction-review-20261216/music/README.zh.md#beauty)），并立下自检边界：「若将『美』换成『容易辨认』或『符合规则』，整段论证仍一字不用改，就先承认它解释的是后者」（[#next L80](../history/explorations/direction-review-20261216/music/README.zh.md#L80)）。但概念上拆开，不等于已有实证分离。唯一一项预注册的人类传递检验没有通过：第一至第三代平均相关 0.012031，20 条人链中 10 条为正，单侧置换 $p=0.2308$（[鼓点 L10–L12](../empirical/human/drum-lines/README.zh.md#L10-L12)）；设备播放记录与第一人的对应高达 0.9733，到第二人亲手敲出时只剩 0.0370，而「记录分不出他听到了多少、想保留什么和能够敲出什么」（[L36](../empirical/human/drum-lines/README.zh.md#L36)）。从振幅与谐振推美学的旧作已收回（[`DE-18`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L116)），离散心智吸引子映射人类神经动力学也已在公开数据上 0/5 失败（[`DE-21`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L128)）。所以这条线的诚实状态是「未」：实证分离本身就是待做的实验。新材料若能独立改变总时长与段内某一拍的位置，就能看后人能否分别接走二者。

---

## 第四部分 · 三句自我质询

### 一、我们的核心词表在实验前排除了什么？

- **容许类与安全谓词是给定的。** `FiniteLog` 的 `D` 与 `Safe`、`LandedCatch` 的季长与两湖、organizing-action 的目标与静默之义，都在定理之前写好。这本身没错，错在转述时忘了它们是输入。
- **防火墙标签排除了正面结果。** 每次运行都盖 `NEVER_CERTIFIED_BY_FINITE_LOGS` 与 `PARAM_INDEP_UNDECIDABLE`。可 `FiniteLog` 本身也证了落定流类上从 `K` 起**有**精确证书（[`settledByCertifiedIff`](../formal/Dao/Core/Kernel/FiniteLog.lean#L309)）。若某个真实设定恰属这一类，现在的词表会把它报错。
- **原问中有、词表中没有的量。** 省下的劳归于谁（Q5）；胜出购入的算力（Q4）；跨季的生息（Q6）；不能退出的人靠什么托底（[护开 L634](../history/pieces/foundations-and-logic/theories/keep-the-possibility-space-open/README.md#L634)）；选择坏的权利与 2026 年自由结社限制之间的冲突（[护开 L604 起](../history/pieces/foundations-and-logic/theories/keep-the-possibility-space-open/README.md#L604)）。「余量」「锁定」「隔界」「敞镜」这些词都描述系统怎样守住自己，没有一个描述成果怎样分给承受者。（Round 2 后，形式核心有了承受者余力 `BearerSafe` 与跨季存量的玩具模型，见 Q4–Q6 补充；实测量表仍无。）

### 二、哪些地方仍在无意中偷喂「我们本想解释的能力」？

- **`EX2` 的答案键**（链 I）：扎实答案固定在位置 1，外部量表臂直接拿到全部答案。
- **`LA4` 的告知**：B1 与 B2 只比较告知与否，起点处告知就把 Qwen 的期末期望余量从 4.3151 压到 1.9361（[L50](../empirical/llm/la4-stage-b-llm-modal/RESULTS.md#L50)）。「关心海鸟」若是要解释的能力，海鸟的需要是我们写进提示的。
- **`[NSVP-meta]` 的初值**：锁定的初值曾被硬编码为 `true`（[`DE-05`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L89)）：要解释的锁，开头就给了。
- **organizing-action 的停止位**：作者自己逐项点名了给定物（链 IV），这是做对的示范；危险在于后来的转述只留下「组织了动作」。
- **中华本的名表**：名由 AI 从文献中定下，再拿去对应同一套律。「约定之成要打破一个对称」（Q13），在这里打破对称的是我们。

### 三、怎样防止本地可核验的工程与证明循环，自己变成《大同未来》所警示的选择锁定？

把 L36 原句逐字套到我们自己身上：「若独以胜负取法，则胜者之术得传，胜者之利复以增其算力。」我们的「胜负」是通过与否，「胜者之术」是最容易变绿的做法，「算力」是共享机器的时间、Lean 编译与子代理配额。这台机器上全量运行要几小时，并让别人的检验超时：最容易变绿的线占去的算力越多，别的线越难被检验。这是字面意义上的锁定条件，不是比喻。原句也给了对策，我们照着做：

1. **「器之良否，当验于用器之人。」** 一项工作的好坏，由后来者能否沿着它亲自走一遍、并据此纠正我们来判（[我们怎样求真 #shared-inquiry](HOW-WE-INQUIRE.zh.md#shared-inquiry)），不由绿灯数判。
2. **「所省之力未归于人，则更其法。」** 一行账本变绿，若没有改变任何人的哪一次选择，就不加行、不扩展（[总纲 #when-to-continue](../AGENTS.md#when-to-continue)；`LOOP.md` 规则 1：不超过 15 行）。
3. **「弊虽已见，其法犹传」是要防的那一步。** 败绩已见而做法照传，正是本文 Q4、Q5 的处境。对策是让证伪向上传播（`LOOP.md` 规则 2），并保留全部败绩与红牌，而不是在下一轮重新包装。
4. **词表要能容纳我们赢不了的结果。** 若一个标签对每次运行都一样，它就不再是测量（第四部分一）。
5. **算力的分配本身要受原问约束。** 先跑能改变判断的最小检验，全量留到阶段末；同一任务在跑就复用结果。这条机器规则，其实是《大同未来》在本库内部的一个小实例。

---

## 本文最可能被推翻之处

- 状态判别是 AI 读法。最弱的两处：Q12 判「已真答」依赖逐句对应章自己的类别；Q13 依赖仅存于 `archive/v1-final` 的 `SharedCodes`，主干 `formal/` 中没有对应模块。（2026-12-22 补：现已由 [`SharedSigns.lean`](../formal/Dao/Core/Communication/SharedSigns.lean) 在主干重证，归档没有的几处也列在 Q13 的补充里。）
- Q5「全库无处接住」是一个全称否定，只按 `LOOP.md`、`formal/Dao/` 与所列母题检索过；`history/` 中若有未入索引的分配模型，这一判就要改。（形式一侧已由 Round 2 的 `CompoundingLockIn` 改判，实测一侧仍成立。）
- 链 IV 第 4 点的 `Observation.Response.conflict` 对应未经核实，只是结构同型。

**检查范围。** 本文只读；未运行任何构建或测试。所引行号与锚点均在基线 `13dacad3d7` 的工作树上逐一核对；全部相对链接经脚本核验可解析。全量检验不在本文范围内。

---

## 现状补充（2026-12-23 · Phase 1–3 历史考古与洞察找回，不改基线正文）

### 一、《大同未来》归属澄清与全库总判边界（基线第 1–246 行锚点及 `MANIFEST.json` SHA-256 保持不变）

1. **原件归属拆分**：[`datong-future-2026-11-18.md`](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md) 第 3 行将整份文件题为「Ren 在 Codex 中的原话」，因此将 `L25, 29, 32, 36` 辨识为供 Ren 批评修改的 AI 起草文言段落属于基于文本内证的**归属推断**：依据第 17 行明确写有「我不擅长写古文，但是你可以」及 Ren 在 `L27, 30, 34, 38` 的逐段批驳（存档对话与保留手稿对应同一 Git blob `945d7d1fbf...`，无独立助手对话记录），从而将 `L5–21, 27, 30, 34, 38` 拆为 **Ren 原话（`Ren verbatim`）** 的要求与批驳，而将 **`L25, 29, 32, 36`** 拆为供 Ren 批评修改的 AI 起草文言段落。
2. **对本文引用的精确适用范围**：本归属推断适用于本文全部引用《大同未来》`L25, 29, 32, 36` 文言句段或混合概括之处（包括第 `7, 9, 29, 30, 31, 63, 71, 73, 78, 152, 178, 206, 230, 232–234, 236` 行，其中第 `7, 9` 行摘要所涉来源同时包含 Ren 原话与 AI 拟稿）；**明确排除 `Q7`（第 `32, 84` 行）**，因其所引 `datong-future` 第 `5` 与 `15` 行确属 Ren 亲口原话。[`datong-future-2026-11-18.md`](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md) 原件不作任何修改，以保持 [`MANIFEST.json`](../history/pieces/MANIFEST.json) SHA-256 校验完整。
3. **Phase 1–3 总判与不变量保持**：Phase 1（4 条试点线）与 Phase 3（Batch 1、2A、2B、3、4，及 7 项**已标明的**校准核查均未误判——评审知情，不作盲测证据；其中第 7 项原登记直路径在归档中缺失，已改按同名快照 `integration-snapshots/generative-basis-overview.md` 复核通过）对现役 `main` 科学论断的推翻数（`Changed`）为 **`0`**；[`DE-20`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L127) 严格维持 `[STANDING]` 不予复活；[`docs/LOOP.md`（`L11` 行）](LOOP.md#L23)与真人试次 `不做` 决议在那一轮原封未动。旧心智全图 `PedagogyAndTransformation.lean` 模块一第 1、3 节之证明–散文越界补充，已并入 [`docs/design/MIND-GENESIS.zh.md`](design/MIND-GENESIS.zh.md#L71-L76)（「三处」）。
4. **停机规则诚实披露**：Phase 1 四条试点线在 `#4` 停机点之后曾另有越界精读（分别多读 `8、8、8、19` 份原件，现役推翻数仍为 `0`，已纳入 Phase 2 门禁审阅）；Phase 3 各批实盘子桶均在规定停机点（`#4` 或全量 `1A=2/2`）停机且未作 `+4` 扩展；Batch 4 在 `#4` 停机后曾对第 `#5` 项（`archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/full-picture-conjecture/outputs/cross-session-completeness.md`，`AI-authored mechanism` / `Unchanged`）作停机后核对，按停机规则属于越界阅读，**已从合规实盘指针清单中剔除，不计入合规样本产出**。
5. **补录 `sources/15` 全量打捞两项定位与术语边界（2026-12-23）**：
   - **`T1-14` 全景表述线索补录**：`archive/v1-final:sources/15-codex-theory-conversations/2026-11-23-be-the-new-coordinator.md:L133-L135` 记有 Ren 当时的一种探索性全景表述（`"one way i frame it is ..."`），希望它成为能照亮跨尺度复杂适应系统如何在学习、变化与协作中保有并演化未来可能的对齐理论；此处仅作连接 `Q10`/`Q14` 与跨尺度组合的线索（非最终定名），仍严守 `DE-13`/`DE-30` 反借用声望防火墙。
   - **`T1-18` 基础原语去市场隐喻约束**：`archive/v1-final:sources/15-codex-theory-conversations/2026-10-06-nondual-core-tree-continuation.md:L7-L21` 中 Ren 指出把基础记录/写入代价称为「付费记录」过于市场化、不够基本；既有 `CONCERN-AND-REVISION.zh.md`（叙述文本）与冻结合成件 `PC1/PC2` 保持原名与故事语境不变，新基础原语与推导优先使用物理/因果条件变化表述。

### 二、单行指针索引（`问题 → 原件行号 → 判定`，去重；仅记无隐私摘录的命题、改述与 Git 指针）

#### Phase 1 指针（9 项）

1. `Q10 / 上游认知筛选与盈利训练场` → `archive/v1-final:theories/alignment-selection-on-cognition/README.md:30,60,70-74,216-224` → 判定：`Unchanged`（保留为未关闭上游问题指针；严格拆分归属：`L30,60,68,70-72` 为 Ren 原话引用，`L74` 为 AI 读法且 `β` 仅为掩蔽参数而非谱系独立——独立监督需训练谱系/数据/资金/权限独立，`L216-224` 为非逐字中文翻译协作重建）。
2. `Q8 / 内生加速新奇度` → `archive/v1-final:theories/memories-and-working-style/README.md:22` & `archive/v1-final:theories/memories-and-working-style/synthesis-all.md:97` → 判定：`Unchanged`（`paper-en.md:112-114` 已有 Physical Pace-Margin Ceiling 与 `TimelyObservation.lean:23-39`；仅留指针指向由部署系统自身内生加速的新奇度）。
3. `Q5 / 私有账选择障碍、Robodebt 护栏与去地位化供给` → `archive/v1-final:theories/becoming/history/RECIPIENT-CORRECTION.md:17,40-51`; `archive/v1-final:sources/33-governance-recourse-2026-10-06/reading/report-ch20-web-excerpts.txt:341-345,426-430`; `archive/v1-final:theories/the-fork-and-cooperative-infrastructure/README.md:62,104,273,294,310,352` & `archive/v1-final:sources/06-zhishan/whitepaper/drafts/v0.2.md:122` → 判定：`Unchanged`（作有界指针与外推护栏，`Q5:75` 已明言 `BearerSafe` 不推出分配，不推翻定理，不改 `不做`；拆分 `L310` Ren 原话、`L352` 暂定转写、`L62` AI 读法、`L273`/`L294` Ren 修正与 `v0.2.md:122` 六特征清单）。
4. `Q4 / 认知自然化 vs 知情保证僵局` → `archive/v1-final:theories/selfishness-spiral-and-narrative-value-frames/README.md:66`; `archive/v1-final:theories/alignment-selection-on-cognition/README.md:42` → 判定：`Unchanged`（在 `COOPERATION-AND-RENEWAL.zh.md:5-9,125-131` 之外，留指针标出认知同化与鹿猎保证僵局、生存压力感知之未测区分）。
5. `Q15 / 实体间去相关独立演化` → `archive/v1-final:theories/memories-and-working-style/README.md:22`; `archive/v1-final:theories/memories-and-working-style/synthesis-all.md:97,101`; `archive/v1-final:theories/selfishness-spiral-and-narrative-value-frames/README.md:102` → 判定：`Unchanged`（与 NOAA 单池混合组合含 50% 雪蟹未算相关系数独立，留作开放研究指针）。
6. `Q11 / 上下文编译透镜 Σ 与 departure as debt` → `archive/v1-final:theories/context-as-existence-runtimes/README.md:72,132,148,156,162-164,465,466,539,548,949,1013` → 判定：`Unchanged`（留指针备查运行时替代设计，严格拆分归属：`L949` 对应 `archive/v1-final:sources/14-claude-code-prompts/Users-ren-repos-ember.md:1572` Ren 类比 vs `L1013` 为 `ember/SPEC.md` §9.5 AI 规范性表述；`L465` 三名独立评审要求可感知回执、`L466` `imposed` 合法同意状态、`L539` 被推翻拒绝仍记录并标后继为 `imposed`、`L548` 单一外部评审 `codex-gpt-5.md:11` 对自传与能动性之批评）。
7. `Q12 / 跨文明低信任制度免疫协议比较` → `archive/v1-final:theories/human-solutions-museum/README.md:38-44,72-90` → 判定：`Unchanged`（独立于 `Q12` 先秦语文学统计，记为未启动的制度协议比较指针）。
8. `第三部分三 / 驱动叠加态与修身引导` → `archive/v1-final:theories/drives-narrative-attractors-and-mind/README.md:18,36-38,103,106-108,116-118,138-139,169-174`; `archive/v1-final:theories/memories-and-working-style/synthesis-all.md:84,85,88,89` → 判定：`Unchanged`（严守 `DE-21`，剥离 `L118`/`L138-139` `[C]` 与 `L169-174` `[AI-doc]`，留 `L103,106-108,116-117` `[R]` 驱动叠加态、修身引导及 `L38` Ren 术语让步对照 `L118` `[C]` 反例指针）。
9. `DE-20 / 阴性对照指针` → `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RegimeMargin.lean:736-738,895-896,931-933`; `archive/v1-final:experiments/margin-measured/results/mq6/VERDICTS-mq6.json`; `archive/v1-final:experiments/margin-measured/results/mq3/VERDICTS-mq3.json` → 判定：`Unchanged`（`DE-20` 维持 `[STANDING]` 不可复活；记 `MQ6` 稀释模型预测第 20 天前无崩塌 vs 第 19 天中位实测之晚报，与 `MQ3 F3` 过度预警 `477/754 = 63.26% < 80%` 双向指针）。

#### Phase 3 指针（去重后合规实盘条目，共 55 项，不含校准项与停机后越界项）

1. `Batch 1 · 1A-1 / 方法论、验证漂移与非减约原则（不重提 Phase 1 Q8/Q15）` → `archive/v1-final:theories/memories-and-working-style/README.md:16-36,70-161` → 判定：`Unchanged`（反过家家、零公理与审阅约束已入 `AGENTS.md`、`THEWAY.md` 与 `DE-14`/`DE-33`）。
2. `Batch 1 · 1A-2 / 选择性认知与免疫层同受选择压力之未决张力（不重提 Phase 1 L84-89,97,101）` → `archive/v1-final:theories/memories-and-working-style/synthesis-all.md:295-311` → 判定：`Unchanged`（`AI-authored mechanism` / `reviewer inference`；未闭合张力已记于 `main` `Q10`/`Q11` 与 `THE-WHOLE-PICTURE.zh.md:104`）。
3. `Batch 1 · 1B-1 / 满足需要前之指数增长与无界复利之心智转向` → `archive/v1-final:sources/16-claude-code-directions/2026-09-25-the-mind-not-the-approach.md:7-13` → 判定：`Unchanged`（`L11-13` 为 `Ren verbatim`，`L7-9` 为 AI 摘要；不反驳现役 `main`，`独 ⊭` 下界定为立场边界）。
4. `Batch 1 · 1B-2 / AI 作为非零和行星基础设施与加速滞后使命请求` → `archive/v1-final:sources/16-claude-code-directions/2026-09-26-community-mission-request.md:7-19` → 判定：`Unchanged`（`Ren verbatim`；已由 `main` `Q5`/`Q7`/`Q8` 与 `THEWAY.md` 覆盖）。
5. `Batch 1 · 1B-3 / 关系本体立意与未核历史背景摘录拆分` → `archive/v1-final:sources/16-claude-code-directions/2026-09-26-community-mission-v0.2-request.md:7-41` → 判定：`Unchanged`（`L7-13` 为 `Ren verbatim`，`L15-41` 为未核实 AI 口吻摘要；严守 `DE-23` 且已由 `Q12` 与 `THEWAY.md` 覆盖）。
6. `Batch 1 · 1B-4 / 位置竞争中 AI 辅助外部性与既有文献知情纠正` → `archive/v1-final:sources/16-claude-code-directions/2026-09-26-planetary-technology-and-the-literature.md:7-44` → 判定：`Unchanged`（触发 `1B` 四连 **`STOP`**；被反驳的助手收窄说未进入 `main`，`Q5`/`Q7` 已作处置）。
7. `Batch 1 · 1C-1..3 / 空提示日志占位（无正文）` → `archive/v1-final:sources/14-claude-code-prompts/Users-ren-{Desktop-human-solutions-museum--claude-worktrees-cranky-mclean-c900b3,repos-TencentDB-Agent-Memory,repos-alignment}.md:1-3` → 判定：`Unchanged`（连续第 1–3 条，仅元数据头）。
8. `Batch 1 · 1C-4 / Bonfire 工程去官僚化、停废旧门禁与动态类型边界提示` → `archive/v1-final:sources/14-claude-code-prompts/Users-ren-repos-bonfire.md:6-14,949-1104,2077-2088,2554-2557,2996-3199,4355-5092,6942-6952` → 判定：`Unchanged`（触发 `1C` 四连 **`STOP`**；剔除自动通知后属工程架构与门禁清理，教训已载于 `AGENTS.md` 与 `DE-14`/`DE-33`）。
9. `Batch 2A · W1 #1 / 演化共同体软件蜂群与递归局部契约构想` → `archive/v1-final:sources/15-codex-theory-conversations/2026-09-05-evolving-community-swarms.md:14-515` → 判定：`Unchanged`（早期软件架构探索，已由 `COOPERATION-AND-RENEWAL.zh.md:88` 收录背景）。
10. `Batch 2A · W1 #2 / 蜂群方案与现有代理框架对比请求` → `archive/v1-final:sources/15-codex-theory-conversations/2026-09-07-evolving-community-swarms-comparison.md:11-121` → 判定：`Unchanged`（对比请求与未执行的 AI 分析）。
11. `Batch 2A · W1 #3 / 超越现有系统的社区软件演化愿景指令` → `archive/v1-final:sources/15-codex-theory-conversations/2026-09-07-evolving-community-swarms-next-vision.md:11-598` → 判定：`Unchanged`（未落地早期设计包，不影响现役 `main`）。
12. `Batch 2A · W1 #4 / 蜂群构想稳健性追问与语义漂移反例评注` → `archive/v1-final:sources/15-codex-theory-conversations/2026-09-07-evolving-community-swarms-soundness.md:7-93` → 判定：`Unchanged`（触发 `W1` 四连 **`STOP`**；AI 临界自评与方法论建议）。
13. `Batch 2A · W2 #1 / 拒斥预设正面意义起点、以最小现实前提解释生成与双吸引盆纠偏` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-05-generative-origin-of-significance.md:7-23` → 判定：`Unchanged`（去预设已入 `AGENTS.md#generation` 与 `DE-05`/`DE-10`/`DE-38`，法家分盆见 `L206`，规范边界受 `独 ⊭` 约束。**署名说明（2026-12-23）**：引文块中有两处是 AI 的话，由 Ren 引来回应：第 7 行全段，以及第 11 行首句 `A shared learning mechanism can extend that significance.`；两句同在助手 2026-10-05 15:39:50 UTC 的假设表中，Codex 日志 `01a10a17`，Ren 的消息在 16:02:08 UTC。归档件只提到一处。「拒斥预设正面意义起点」是本库的概括，不是他的原词；他后来对相邻看法有改动，见 `2026-10-24-significance-a-dualist-word.md:9` 与 `2026-11-08-within-becoming-no-should.md:13-19`）。
14. `Batch 2A · W2 #2 / 以生成根基作为全库核心研究方向之重申` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-05-generative-root-research-goal.md:7-13` → 判定：`Unchanged`（已由 `THE-WHOLE-PICTURE.zh.md` 与 `AGENTS.md` 承载，边界已由 `DE-30` 与 `验 ⊭`/`独 ⊭` 标明）。
15. `Batch 2A · W2 #3 / 批准从预测失败中无预置标签获取抽象之有界推进` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-06-abstraction-acquisition-direction.md:7-15` → 判定：`Unchanged`（续做批准；具体问题已入 `main` `Q14`/`DistinctionGenesis`/`DE-10` 边界）。
16. `Batch 2A · W2 #4 / 活动后果如何改变可续条件并反过来重组活动本身` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-06-activity-consequence-reorganization.md:5-6` → 判定：`Unchanged`（触发 `W2` 四连 **`STOP`**；该问已见于 `AGENTS.md`（双向问法）与 `THE-WHOLE-PICTURE.zh.md:15-16`（先双向题辞，后单向之问）。**署名更正（2026-12-23）**：归档件第 6 行的英文问句是 AI 所写、由 Ren 贴回，不是 Ren 的原话。原始 Codex 日志 `01a109b3-9e69-73f2-90ae-d119becb8ac7` 中，助手于 2026-10-06 07:12:58 UTC 写出此句（连加粗），其初稿出自它的子代理（日志 `01a10feb`，07:11:07 UTC）；Ren 于 07:34:40 UTC 贴回；在引文两行中，只有 `return to the main task` 是他自己的话。可说他要求回到此问，不可作他的措辞引用；归档件标注 `Ren's wording follows verbatim` 有误，只读标签不改，以此为准）。
17. `Batch 2A · W3 #1 / 否定将有限状态可辨识定理直接当作古典文本训诂并要求补全未证项` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-16-finite-name-and-open-proofs.md:9-16` → 判定：`Unchanged`（`main` 已将古典文本严格区分为类比或实证语料，符合 `DE-23` 与 `FiniteLog` 边界）。
18. `Batch 2A · W3 #2 / 质疑第二部独立公理地位并拍板收编为条件性章节` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-16-fold-part-ii.md:9-13` → 判定：`Unchanged`（已由 `main` `Boundaries.lean` / `独 ⊭` 与 `THEWAY.md` 吸收固化）。
19. `Batch 2A · W3 #3 / 归档时期 I4 分类表并入次序与数学线范围选择` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-16-i4-decisions.md:9-13` → 判定：`Unchanged`（历史工作流排期选择，已被 `v1.0` 切仓与 `formal/layers.toml` 取代）。
20. `Batch 2A · W3 #4 / 纠偏二元论模块命名并要求结构化统一命名` → `archive/v1-final:sources/15-codex-theory-conversations/2026-10-16-joined-module-names.md:7` → 判定：`Unchanged`（触发 `W3` 四连 **`STOP`**；旧名未入现役 `formal/Dao/`，非二元结构化命名原则已在 `main` 落实）。
21. `Batch 2B · W4 #1 / 物理热力学类比与演化全图边界` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-01-laws-of-nature-and-evolution.md:13-14,26` → 判定：`Unchanged`（`docs/README.md` 与 `THE-WHOLE-PICTURE.zh.md` 已明确无数量前提则不禁止任何关系，物理与演化列为非对齐有界域）。
22. `Batch 2B · W4 #2 / 根网统一与处境判断边界映射` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-01-the-edge-and-situational-judgement.md:9-11,21,25` → 判定：`Unchanged`（`FiniteLog`/`Boundaries` 与预注册口径已覆盖该边界，不从形式根偷渡价值判断）。
23. `Batch 2B · W4 #3 / 停止以根数计进度与完备理解不足以保生成` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-02-a-finish-readers-can-see.md:9,13,17-19,26` → 判定：`Unchanged`（停用根数衡量进度已被 `DE-30` 与上文第 232 行吸收；人试已由后续 `不做` 决议替代）。
24. `Batch 2B · W4 #4 / 跨会话协同推进全景边界` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-02-keep-pushing-the-elegant-frontier.md:7` → 判定：`Unchanged`（触发 `W4` 四连 **`STOP`**；流程续推指令）。
25. `Batch 2B · W5 #1 / 边界入图（高阶反馈回路）、单一相对排名致癌与不执旧词` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-16-no-corners-the-interconnected-map.md:17,31-37,43-45,57-65,157-169` → 判定：`Unchanged`（现役 `AGENTS.md`/`THEWAY.md`/`Boundaries`/`RelativeAlignmentArchitecture` 已吸收；`L35` 对上限隐喻之直觉仅作未展开感受，不构成对 `TimelyObservation` 的反证）。
26. `Batch 2B · W5 #2 / 形式证明先于中英文语言偏见（DE-23 前身）、算力与模型审慎` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-18-the-lean-before-the-words.md:23-27,33,39,45,51,60` → 判定：`Unchanged`（非中文预设偏见已由 `DE-23` 坐实，本地优先与令牌节制已入 `AGENTS.md`）。
27. `Batch 2B · W5 #3 / 多会话主导权归属歧义澄清` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-20-be-the-right-direction-leader.md:3-4,27,31-37` → 判定：`Unchanged`（会话调度歧义说明，不涉理论论断）。
28. `Batch 2B · W5 #4 / 元吸引子研究仅作全图局部、防方向漂移` → `archive/v1-final:sources/15-codex-theory-conversations/2026-11-20-read-first-a-part-of-the-map.md:3,13,53,73,83,89` → 判定：`Unchanged`（触发 `W5` 四连 **`STOP`**；AI 无据归因已当场撤回，现役全景定位一致）。
29. `Batch 2B · W6 #1 / 切仓前仓库结构重组 Window A 授权` → `archive/v1-final:sources/15-codex-theory-conversations/2026-12-03-codebase-restructuring-plan-and-window-a.md:8,12,16` → 判定：`Unchanged`（工程整理授权，已被 12-10 切仓与 `DE-32` 覆盖）。
30. `Batch 2B · W6 #2 / Frontier B 先 Lean 后实验并行授权（含简单基线打平或胜出记录）` → `archive/v1-final:sources/15-codex-theory-conversations/2026-12-03-frontier-b-lean-first-parallel.md:8-16,20` → 判定：`Unchanged`（简单基线判负已在 `DE-22`/`TESTS.zh.md` 留档，无现役结论推翻）。
31. `Batch 2B · W6 #3 / 确立见道（Seeing the Way）作为立意门牌而非自称具备智慧` → `archive/v1-final:sources/15-codex-theory-conversations/2026-12-03-seeing-the-way-doorplate-and-intent.md:9,13,17` → 判定：`Unchanged`（现役 `README.md:1` 已采用见道门牌）。
32. `Batch 2B · W6 #4 / 委托撰写含正面形式回答与五大硬墙及败绩的 Alignment 论文` → `archive/v1-final:sources/15-codex-theory-conversations/2026-12-04-ai-alignment-flagship-paper.md:9,13-17,22` → 判定：`Unchanged`（触发 `W6` 四连 **`STOP`**；`Paper 15` 已于 `history/pieces/` 修正并按 `DE-31` 分架，现役主线诚实保留硬墙与败绩）。
33. `Batch 3 · 3A #1 / Q1–Q3 早期谱系与第三方记录边界` → `archive/v1-final:sources/00-early-2021-2022/README.md:12,18-40,42-72` → 判定：`Unchanged`（`World of Possibilities` 已入本表 `Q1–Q3`；第三方口述边界已标明，无对现役反证）。
34. `Batch 3 · 3A #2 / NVF 概念框架与选择及崩溃直觉` → `archive/v1-final:sources/01-writings-2025/NVF.md:1-30,256-294` → 判定：`Unchanged`（`AI-authored mechanism` / `collaborative reconstruction`；已被 `main` `Q4`/`Q10`、`DE-05` 与 `DE-21` 界定）。
35. `Batch 3 · 3A #3 / 早期社会阶梯与能动性诗作` → `archive/v1-final:sources/02-wamotopia/2023-2024-wamotopia-repo/Poems/The_Ladder_of_Illusions.md:1-26` → 判定：`Unchanged`（文学意象，不含形式模型或经验断言）。
36. `Batch 3 · 3A #4 / 元吸引子 ODE 骨架与 Prop 4 观测不可区分` → `archive/v1-final:sources/03-meta-attractor/2026-09-28-meta_attractors_v0.1_zh.md:8,28,198-248,350-401,529-548,729` → 判定：`Unchanged`（触发 `3A` 四连 **`STOP`**；关联边界与博弈机理已分别在 `FiniteLog.lean`、`EndogenousLockIn.lean`、`MultiAgentCoSelection.lean` 及 `Observation.Response.conflict` 有零公理对应，归档 `ODE` 阈值未作重证亦非实证校准）。
37. `Batch 3 · 3B #1 / 哲学对抗基准（不可逆性与 A1–A3 边界）` → `archive/v1-final:sources/17-user-provided-2026-10-02/Philosophy_Adversarial_Benchmark_v0.6.md:7-10,30,1114-1159` → 判定：`Unchanged`（`FiniteLog.lean`、`Boundaries.lean`、`THEWAY.md` 已严格形式化对应边界）。
38. `Batch 3 · 3B #2 / v5 交接包导入与归属保留说明` → `archive/v1-final:sources/19-v5-handoff-2026-10-03/README.md:17-25` → 判定：`Unchanged`（归档导入与 SHA-256 校对日志，明示引文未经原始对话逐条复核）。
39. `Batch 3 · 3B #3 / v5.0 情境转向与主-主竞争区分（受 README:19 引文未核对保留约束）` → `archive/v1-final:sources/19-v5-handoff-2026-10-03/v5_0_direction_and_authorial_brief.md:5,9-44,72-147,218-233,260-266` → 判定：`Unchanged`（现役 `MultiAgentCoSelection.lean`、`CoAlignment.lean`、`BrakeReview.lean`、`Boundaries.lean` 与 `Q7`/`Q10` 已采用该有界框架）。
40. `Batch 3 · 3B #4 / v5_0_handoff 目录索引与基线 SHA-256` → `archive/v1-final:sources/19-v5-handoff-2026-10-03/v5_0_handoff/00_README.md:1-45` → 判定：`Unchanged`（触发 `3B` 四连 **`STOP`**；交接包索引，`00_README.md` 本身与 `3B #3` 不同，其所指向的 `01_v5_0_direction_and_authorial_brief.md` 与 `3B #3` 同字节）。
41. `Batch 3 · 3C #1 / 2026-10-05 统一理论推进记录与非实证限定` → `archive/v1-final:sources/21-unified-theory-development-2026-10-05/README.md:5-15,25` → 判定：`Unchanged`（条件建模与哲学论证记录，非实证检验）。
42. `Batch 3 · 3C #2 / 2026-10-05 研究归档与清单对账记录` → `archive/v1-final:sources/22-research-reconciliation-2026-10-05/README.md:1-15` → 判定：`Unchanged`（归档对账说明，无反证）。
43. `Batch 3 · 3C #3 / 2026-10-05 联合形成建模记录与条件性限定` → `archive/v1-final:sources/23-joint-formation-2026-10-05/README.md:5-15` → 判定：`Unchanged`（条件建模记录且明示不主张经验普遍性）。
44. `Batch 3 · 3C #4 / RNA 网络外部文献导入与审计指针` → `archive/v1-final:sources/24-rna-network-evidence-2026-10-05/README.md:1-9` → 判定：`Unchanged`（触发 `3C` 四连 **`STOP`**；外部 PDF 谱系注记）。
45. `Batch 3 · 3D #1 / 外部复杂度与量子 Lean 档案边界核查` → `archive/v1-final:sources/ai-formal-proofs-2026/complexity-and-quantum/ANALYSIS.md:3-6,18-24` → 判定：`Unchanged`（`AI-authored mechanism` 交叉索引，显式保留 `⊭` 边界）。
46. `Batch 3 · 3D #2 / Anderson 2018 秀丽隐杆线虫回避数据导入与局限` → `archive/v1-final:sources/biological-scale-correspondence/anderson-2018/README.md:1-11` → 判定：`Unchanged`（数据谱系与量测局限说明）。
47. `Batch 3 · 3D #3 / 古典文本语料导入边界（已由 Q12/DE-23 覆盖）` → `archive/v1-final:sources/chinese-classical-texts/README.md:1-8` → 判定：`Unchanged`（语料导入注记，明示未逐字校勘）。
48. `Batch 3 · 3D #4 / 中华思想脉络 v1.0 数据规模与非完备声明` → `archive/v1-final:sources/civilization-thought-v1.0/README.md:7-19,41` → 判定：`Unchanged`（触发 `3D` 四连 **`STOP`**；上文 `Q12` 第 114 行已准确引用 `5,673` / `3,249` 规模并保留非完备边界）。
49. `Batch 4 · #1a / 多主体不可通约结果向量与受阻纠偏分类（AI 草案获 Ren 认可）` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/synthesis-context/SESSION-CONTEXT.json#L167` → 判定：`Unchanged`（已由 `THEWAY.md:10-19`、`paper-en.md:9,31,54-60` 与 `MultiAgentCoSelection.lean` 覆盖；`L167` 引文段为 AI 起草、Ren 末尾认可）。
50. `Batch 4 · #1b / 不平等博弈加速可行性边界与对 e/acc 的理论质询` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/synthesis-context/SESSION-CONTEXT.json#L293,L327` → 判定：`Unchanged`（已由 `paper-en.md:112-114,206`、`MultiAgentCoSelection.lean`、`CORE-ARCHITECTURE.zh.md:124` 与 `独 ⊭` 吸收并限定）。
51. `Batch 4 · #1c / 主体与环境非二元性（需信息流）及现实自身趋向追问` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/synthesis-context/SESSION-CONTEXT.json#L407,L435` → 判定：`Unchanged`（`L407` 首段为被 Ren 否定的 AI 总结；非二元互联已入 `THEWAY.md:28,71-73` 与 `AttentionAndCompression.lean`，而由现实动力学推出「善」已由 `Boundaries.ParamIndep.notEntails`、`Q7`、`Q13` 严格划界）。
52. `Batch 4 · #2a / 完美对齐 AI 配未对齐竞争人类仍不稳及只停训不改思维仍未就绪` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/full-picture-conjecture/work/cross-session-completeness/thread-retrieval.json#L105` → 判定：`Unchanged`（已入 `Q10`、`CoAlignment.lean`、`BrakeReview.lean` 与 `THEWAY.md`）。
53. `Batch 4 · #2b / 机制设计反驳绝对腐败公设、元吸引子新颖性追问与处境性（situationality）澄清` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/full-picture-conjecture/work/cross-session-completeness/thread-retrieval.json#L127-L128` → 判定：`Unchanged`（`L127` 为 `userMessage` 类型头，`L128` 正文含两段粘贴的 AI 审稿文本与 Ren 逐条回复；`main` 经 `AGENTS.md:5`、`MultiAgentCoSelection.lean`、上文第 206 行与 `DE-05`/`DE-23` 已如实保留条件化与处境性边界）。
54. `Batch 4 · #3 / 补完会话续推指令（与 #1 L385 同源去重）` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/completion-supplement/SESSION-COMPLETION.json#L23,L87` → 判定：`Unchanged`（纯流程续推指令，连续第 3 条）。
55. `Batch 4 · #4 / 各基石共享的健康延续生成不变量追问` → `archive/v1-final:sources/20-codex-theory-sessions-2026-10-05/root-of-wisdom/work/differentiation/session-snapshots.json#L22,L60` → 判定：`Unchanged`（触发 `Batch 4` 四连 **`STOP`**；`L60` 与 `#1:L230` 去重；已由 `AGENTS.md`、`THEWAY.md:35`、`Q3`/`Q8`/`Q15` 吸收，且受 `DE-20` 与 `独 ⊭` 约束）。
