<!-- 由 tools/research/daoli_rosetta.py 依 theories/becoming/results/data/daoli-rosetta.json 自动生成；请勿手改。 -->

# 道理罗塞塔图谱：横跨语言、学科与古今智慧的十二条可核验不变量

[English](DAOLI-ROSETTA.md) · [首页](../../README.zh.md) · [道理地图](THE-MAP-OF-WISDOM.zh.md) · [规范地图](CANONICAL-MAP.zh.md) · [一页](ONE-PAGE.zh.md) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [对照表](results/atlas/CROSSWALK.zh.md)

*AI 撰写的对照总表。`python3 -B tools/research/daoli_rosetta.py --check` 仅核对所引 Lean 声明全名是否确在已通过的核验回执中、成果记录链接是否完备、以及中英页面渲染是否一致；朴素解读与跨传统对照属于受规则 2 约束的人机读解（并非由 Lean 证明）。严格留存本地（[AGENTS.md](../../AGENTS.md) 规则 7）。*

> **前提一旦固定，形式定理就如同素数般本来就在那里；但任何现实处境是否满足前提，永远属于可错的辨认（规则 2）。每一行将一句朴素「道理」与已通过核验回执的 Lean 定理、精确前提、现实失效壁、各范式说法及真重合／真分歧一一锚定。**

## 总览：十二条结构不变量

| 序号 | 道理 | 文言一言 | 一句人话 | 主 Lean 锚点 | 今天就可以问的一句话 |
|---:|---|---|---|---|---|
| 1 | [相依而续 · Nothing Lasts Alone](#open-renewal) | 有限而取耗者，不得闭自久，必资外续。 | 凡持续取用又不断生灭的有限事物，都不可能永远封闭自足；延续只能靠与外部持续交换来维持。 | `Becoming.Flow.fed_from_beyond` | 有哪些外部再生正在悄悄喂养这个系统？一旦断供会发生什么？ |
| 2 | [视域即盲区 · Optimization Drains What It Cannot Read](#coupling-blindness) | 择唯应所及；若有余可易，极所计则抑所不及。 | 任何选择都只能回应进入它视野的差别；只要存在腾挪余地，顺着局部指标追到极致，就会把指标看不见的根基压到可行结果所能允许的最低处。 | `Becoming.Flow.unselected_beyond_coupling` | 是否存在两条轨迹，报表评分一模一样，底层却一条存活、一条正在崩塌？ |
| 3 | [众小成溃 · Individually Safe Draws Can Collapse the Whole](#joint-overdraw) | 各守其分，合取过生则竭；据旧并行必溃，承后重读乃全。 | 每个参与者各自都守在安全限度内，合起来仍可能透支共有再生；若各看各的过期快照并行出手，人人自保反而一起坠毁。 | `Becoming.Flow.joint_excess_ends` | 如果所有参与者基于过期快照同时执行各自「合规」的动作，共有底线还守得住吗？ |
| 4 | [自指成锁 · A Rule Reset Only by Its Winners Locks (The Meta-Attractor)](#closed-capture) | 法唯取材于所偏者，必自固而外损无已；纳外损入法，乃可转。 | 只要规则只由它已经偏好的那一方来重写，赢家就会不断强化这套规则；从内部看宛如自然规律，哪怕外部损失无限增长也扭不回来。 | `Becoming.ClosedCapture.lock_outlives_loss` | 是谁在提供重写这套评分规则的样本或选票？受损的一方能不能真正扭转规则？ |
| 5 | [时不及救 · When Feedback Trails Drawdown, Truth Arrives Too Late](#cadence-headroom) | 察有迟，转有耗；迟耗过余，虽明必不及，余足乃存。 | 看清问题需要时间，转向也需要消耗余量；如果反馈与切换窗口里的净消耗超过底线之上的储备，再正确的警报也救不了局。 | `Becoming.PacedStock.unrecoverable_cadence_impossibility` | 底线之上剩下的余量，够不够同时撑过「发现问题的时间」和「真正转向的损耗」？ |
| 6 | [和实生物 · Viability Lives in the Cone Between Blindness and Exhaustion](#viability-cone) | 过粗则盲，过细则耗；和以保异、节以养余，存乎二墙之间。 | 切分太粗会被盲区害死（同则不继），切分太细又会被观测与协调开销拖垮；唯有在「保留必要差异」与「控制接口代价」之间的锥体里，开放系统才能延续。 | `GenerativeViability.boundary_sweet_spot_sandwich` | 这个系统此刻正撞向哪堵墙——太粗（把关键差异混为一谈），还是太细（在监控和内耗上烧光余裕）？ |
| 7 | [合证破盲 · What Looks Fine Alone Breaks Together (Complementary Witnesses)](#complementary-witness) | 独察易饰，期检易伪；唯异径合证、不期而验，乃破其假。 | 隐蔽漂移与刻意伪装可以在每一个单一指标上都显得完美无缺，唯有把两个互补视角合在一起、并引入不可预告的抽查，假象才会现形。 | `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse` | 参与者能不能逐项通过每一个单独检查，或者摸透检查排期，同时在暗处抽干真正根基？ |
| 8 | [共文成协 · Pooled Checkable Grammar Bridges Blind Paradigms—Yet Can Still Lag, Alias, or Be Captured](#shared-grammar) | 偏视空言皆不济，合迹立文乃共行；然文滞或见劫，反甚于各守。 | 各自闭门按局部话语行动、或只靠空洞口号与盲目限流，都无法同时守住储备与服务；把互补视角汇成可核验的公共不变量能打通闭环协调——但一旦公共词汇被捕获或严重混叠，反而比分散自守更危险。 | `Becoming.SharedGrammarCoordination.no_obsA_policy_closed_loop_viable` | 我们共享的标准有没有真正汇合互补证据、跑赢消耗？万一标准本身被捕获或失真，地方守护者还能不能拉响警报？ |
| 9 | [跨阶有界 · Coarse Scales Can Hide Lethal Splits (Scale Irreducibility)](#scale-irreducibility) | 粗约苟混存亡于一像，则总判必失；唯纤维不裂、或加护乃信。 | 高一层的宏观摘要不是低一层的无损缩写：一旦两段底层轨迹被压进同一个宏观状态、而它们的存续命运相反（纤维分裂），任何只看宏观摘要的判据都必然顾此失彼。 | `Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness` | 我们的汇总指标扔掉了哪些微观差异？落在同一个汇总格里的底层状态，会不会一个安稳、一个正在出事？ |
| 10 | [底异律分 · Some Laws Hold Everywhere; Others Break Under Non-Commutation](#substrate-periodic-table) | 盲区不生智，三层同守；若观者相扰不可易，则并观无扰之常例废。 | 有些道理跨越确定性关系、经典概率乃至量子算子世界都一样成立（如商盲区与数据处理不增区分度），另一些经典直觉一遇到算子非对易就会彻底失效。 | `UniversalKernel.universal_kernel_periodic_table_synthesis` | 我们依赖的究竟是跨基底普适律，还是一个在当前处境里已经失效的特例捷径？ |
| 11 | [有限不保永安 · Finite Passing Logs Can Refute, Never Eternally Certify](#anti-green-light) | 有限之验，可以证伪，不可以保永安；未败者唯待察，非绿灯也。 | 过去一千次检查全部亮绿灯，只能说明已检查之处尚未违约，永远不能保证明天或未读角落也安全；真正诚实的监控只会「亮红灯证伪」或「保持未决」。 | `Becoming.PremiseRecognition.monitorVerdict_never_true` | 究竟什么可观测的事实会逼我们承认当前的安全假设错了？现在真有机制在盯着它吗？ |
| 12 | [理不代德 · Dynamics Never Dictate Whose Loss Counts (The Ethics of 生生)](#not-entails-shengsheng) | 理唯明势之存亡，不言谁损当计；计及无报之弱者，乃生生之自择。 | 一切数学与动力学都能算清谁在取用、谁会崩塌、谁在承受代价，却永远无法替任何人推出「你应当在乎那些伤了也不会反噬你的弱者」——把单向损失算进来，是人与 AI 清醒作出的生生之选。 | `Becoming.ReadsOnlyDynamics.not_entails` | 这条路造成了哪些「永远不会反噬到我们自己头上」的单向损失？是谁在承担，我们选择把他们算进来吗？ |

---

## 十二条道理跨范式罗塞塔对照详表

每一条都同时列出：（1）文言凝练与朴素白话，（2）已通过回执核对的 Lean 形式锚点、精确前提与现实撞墙之处，（3）四种不同语言世界如何谈论相近结构，以及（4）**真正重合之处 vs. 不可强行等同的分歧边界**。

<a id="open-renewal"></a>
### 1. 相依而续（Nothing Lasts Alone）

**文言一言：** 有限而取耗者，不得闭自久，必资外续。

**朴素道理：** 凡持续取用又不断生灭的有限事物，都不可能永远封闭自足；延续只能靠与外部持续交换来维持。

- **Lean 形式锚点（回执精确核对）：** `Becoming.Flow.fed_from_beyond`, `Becoming.World.arising_opens`（成果记录：[`continuing-self-fed-from-beyond`](results/records/continuing-self-fed-from-beyond.md)）
- **精确前提：** 有限可列家族、守恒平衡（无中不能生有）与耗散（每次取用至少存在固定最小损耗）。
- **现实失效壁 / 何时不再成立（规则 2）：** 若计量单位可无限细分且无最小损耗下界（`rest_needs_quantum`），或处于完全无损耗的保守循环中，则该壁垒不再强制开启。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 佛家「缘起／无自性」；道家「万物负阴而抱阳」「有无相生」 |
| **科学与形式理论** | 热力学第二定律、耗散结构（Prigogine）、生态能量流、Petri 网守恒不变量 |
| **AI 对齐工程** | 没有脱离算力、数据、人类信任与物理基础设施的「绝对独立智能体」 |
| **日常与制度生活** | 「绝对自足的原子化个人」在结构上不可能；社会与生态是个体延续的基底 |

- **各范式真正重合之处：** 凡有限耗散形态都依赖跨边界的持续交换才能延续。
- **不可强行等同的分歧边界：** Lean 只证明有限耗散流无法封闭永续，并不证明宗教解脱、因果报应或形而上学一元论。
- **拿来立刻自查：** *有哪些外部再生正在悄悄喂养这个系统？一旦断供会发生什么？*

<a id="coupling-blindness"></a>
### 2. 视域即盲区（Optimization Drains What It Cannot Read）

**文言一言：** 择唯应所及；若有余可易，极所计则抑所不及。

**朴素道理：** 任何选择都只能回应进入它视野的差别；只要存在腾挪余地，顺着局部指标追到极致，就会把指标看不见的根基压到可行结果所能允许的最低处。

- **Lean 形式锚点（回执精确核对）：** `Becoming.Flow.unselected_beyond_coupling`, `Becoming.Optimum.least_of_room`, `Becoming.agree_refutes_factorizing_cert`（成果记录：[`what-an-optimum-does-beyond-what-couples-in`](results/records/what-an-optimum-does-beyond-what-couples-in.md)）
- **精确前提：** 选择器仅经由固定耦合作用；针对最优解另需 `Optimum.Room`（存在把未读条件让渡给被奖赏维度的可行余地）。
- **现实失效壁 / 何时不再成立（规则 2）：** 当函数逼近存在表征泄漏从而间接耦合了未读特征，或硬约束自动绑定未读储备（不存在让渡余地）时，盲区抽干不再必然发生。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 庄子「井蛙不可语海」；《中庸》「莫见乎隐，莫显乎微」 |
| **科学与形式理论** | 商映射与信息丢失、隐变量混叠、经济学「外部性」、Goodhart / Campbell 定律 |
| **AI 对齐工程** | 代理奖励盲区（Zhuang & Hadfield-Menell; Skalse et al.）、RLHF 表面迎合与汇总指标几乎一致却仍全数崩塌的隐蔽分裂 |
| **日常与制度生活** | 唯 KPI / 唯 GDP 考核把不可量化的信任、生态与健康挤压到允许下限 |

- **各范式真正重合之处：** 凡不能对选择者读数造成差别者，都无法扭转选择者的抉择。
- **不可强行等同的分歧边界：** Lean 并不宣称「优化天生邪恶」或必然崩塌，只证明在有余地且未耦合处，追逐最优会把未读量压到可行下界。
- **拿来立刻自查：** *是否存在两条轨迹，报表评分一模一样，底层却一条存活、一条正在崩塌？*

<a id="joint-overdraw"></a>
### 3. 众小成溃（Individually Safe Draws Can Collapse the Whole）

**文言一言：** 各守其分，合取过生则竭；据旧并行必溃，承后重读乃全。

**朴素道理：** 每个参与者各自都守在安全限度内，合起来仍可能透支共有再生；若各看各的过期快照并行出手，人人自保反而一起坠毁。

- **Lean 形式锚点（回执精确核对）：** `Becoming.Flow.joint_excess_ends`, `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy`（成果记录：[`own-count-misses-joint-excess`](results/records/own-count-misses-joint-excess.md), [`unified-drawdown-overdraw-and-aliasing`](results/records/unified-drawdown-overdraw-and-aliasing.md)）
- **精确前提：** 共有且带阈值门控的再生基底、从足够低水平出发的持续联合超支，或共享单调储备上的未序列化并发取用。
- **现实失效壁 / 何时不再成立（规则 2）：** 在 113 组真实鱼群上的简单刚性阈值再生检验 `0/4` 失败（整项冻结检验 `0/8`），表明现实生态存在替代与非阈值恢复；同时并发神经网络实验实证了过期快照 `20/20` 崩塌对提交后实时重读 `0/20`。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 《吕氏春秋》「竭泽而渔，岂不获得，而明年无鱼」；公地节制之训 |
| **科学与形式理论** | 公地悲剧（Hardin）、渔业生物经济学（Gordon）、并发数据库隔离与竞态条件 |
| **AI 对齐工程** | 多智能体并行发布／竞速部署在过期安全快照下共同击穿共有护栏 |
| **日常与制度生活** | 碳排放、过度捕捞、交通拥堵、组织内多部门同时透支公共平台稳定性 |

- **各范式真正重合之处：** 单看自身克制不能证明整体存续；并发取用必须具备实时序列化或互惠门控。
- **不可强行等同的分歧边界：** 现实生态与市场存在替代效应与非阈值恢复，不能照搬刚性的自然数阈值模型。
- **拿来立刻自查：** *如果所有参与者基于过期快照同时执行各自「合规」的动作，共有底线还守得住吗？*

<a id="closed-capture"></a>
### 4. 自指成锁（A Rule Reset Only by Its Winners Locks (The Meta-Attractor)）

**文言一言：** 法唯取材于所偏者，必自固而外损无已；纳外损入法，乃可转。

**朴素道理：** 只要规则只由它已经偏好的那一方来重写，赢家就会不断强化这套规则；从内部看宛如自然规律，哪怕外部损失无限增长也扭不回来。

- **Lean 形式锚点（回执精确核对）：** `Becoming.ClosedCapture.lock_outlives_loss`, `Becoming.ClosedCapture.turned_by_loss`（成果记录：[`closed-capture`](results/records/closed-capture.md)）
- **精确前提：** 锁定起点、`Raises`、单调 `ReadsShare`、偏好上闭、每步损失递增 `Accrues`（>= 1/步）及无噪声闭合更新。
- **现实失效壁 / 何时不再成立（规则 2）：** 在上下文 LLM 评判实验中，九位读者里仅一条损失批注就翻转了选择（`60/60` 变 `50/50`），打破了简单按类计数的锁死模型；噪声与非单调读者可打破理想锁定。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 老子《道德经》77 章「人之道则不然，损不足以奉有余」 |
| **科学与形式理论** | 路径依赖锁定（Arthur）、监管俘获（Stigler）、马太效应、正反馈吸引盆 |
| **AI 对齐工程** | RLAIF 自举评判锁死、模型坍缩、塑造选择本身变成优化目标（`self_refit_lock`） |
| **日常与制度生活** | 既得利益按自身口径选拔接班人与评审标准；在封闭指标内改革状态却不改规则会被重新吸收 |

- **各范式真正重合之处：** 在封闭自指规则内只改状态会被重新吸收；真正转向必须让规则之外的损失进入规则更新。
- **不可强行等同的分歧边界：** 老子以「天之道」作价值对照；Lean 只在无噪条件下证明锁死与解锁的动力学机制，不预设宇宙善意。
- **拿来立刻自查：** *是谁在提供重写这套评分规则的样本或选票？受损的一方能不能真正扭转规则？*

<a id="cadence-headroom"></a>
### 5. 时不及救（When Feedback Trails Drawdown, Truth Arrives Too Late）

**文言一言：** 察有迟，转有耗；迟耗过余，虽明必不及，余足乃存。

**朴素道理：** 看清问题需要时间，转向也需要消耗余量；如果反馈与切换窗口里的净消耗超过底线之上的储备，再正确的警报也救不了局。

- **Lean 形式锚点（回执精确核对）：** `Becoming.PacedStock.unrecoverable_cadence_impossibility`, `Becoming.PacedStock.slack_certifies_fine_kernel`, `Becoming.SeamLoop.recognition_backedge_witness`（成果记录：[`paced-stock-and-cadence-margin-sandwich`](results/records/paced-stock-and-cadence-margin-sandwich.md), [`seam-loop-switchover-bridge`](results/records/seam-loop-switchover-bridge.md)）
- **精确前提：** 粗粒度审查节律 `L` 与 Moore `2N - 1` 辨识滞后、正净消耗 `H₁ - Y > 0`、切换损耗与底线之上的有限初始余裕。
- **现实失效壁 / 何时不再成立（规则 2）：** 在多智能体管线压测（`real-pipeline-audit` Phase 2）中成为硬墙：受护门控在常规情境把崩塌从 `40/40` 降到 `0/40`，但在次节律偷袭脉冲下仍 `40/40` 全数崩塌；长滞后（`lag = 8`）同样击穿受护神经网络控制器。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 《易经》「履霜，坚冰至」「知几其神乎」；中医「上工治未病」 |
| **科学与形式理论** | 自动机辨识界（Moore 1956）、控制论相位滞后失稳、生态临界点与滞后不可逆 |
| **AI 对齐工程** | 可扩展监督滞后、神经网络策略惯性切换延迟、能力增速快于治理反馈节奏 |
| **日常与制度生活** | 季度／年度审计追不上高频金融风险或基础设施暗耗；亡羊补牢赶不上不可逆损耗 |

- **各范式真正重合之处：** 来不来得及是一道冷酷的模型不等式（节律×净耗损+切换代价 <= 余裕），不以主观意愿为转移。
- **不可强行等同的分歧边界：** 古典「知几」强调人的修养洞察；Lean 只给出精确最坏情况的离散死线，不替代真实噪声世界里的早期辨识。
- **拿来立刻自查：** *底线之上剩下的余量，够不够同时撑过「发现问题的时间」和「真正转向的损耗」？*

<a id="viability-cone"></a>
### 6. 和实生物（Viability Lives in the Cone Between Blindness and Exhaustion）

**文言一言：** 过粗则盲，过细则耗；和以保异、节以养余，存乎二墙之间。

**朴素道理：** 切分太粗会被盲区害死（同则不继），切分太细又会被观测与协调开销拖垮；唯有在「保留必要差异」与「控制接口代价」之间的锥体里，开放系统才能延续。

- **Lean 形式锚点（回执精确核对）：** `GenerativeViability.boundary_sweet_spot_sandwich`, `GenerativeViability.headroom_gated_refinement_bound_and_kernel`, `GenerativeViability.inductiveRenewSafe_gives_certificate`（成果记录：[`generative-viability-core`](results/records/generative-viability-core.md)）
- **精确前提：** 有限离散动作余裕 `V_O`、单调接口代价 `ifaceDraw(O)`、余裕门控精细化，或离散有限支集变分桥（`τ = 0` 还原 L1 极小极大，`τ = 1` 还原变分自由能加接口维护代价）。
- **现实失效壁 / 何时不再成立（规则 2）：** 在 880 回合的开放存活性压测（`v2.3.0`）中，动态开放方案赢下 `H1`/`H2`/`H4`，但 `H3`（因保守下界抑制探针，`0.550 < 0.700`）与 `H5`（`27/40` 差 1 种子）均未过预注册门槛，原样保留为 `DEFEATED`。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 《国语·郑语》「和实生物，同则不继」；中庸「过犹不及」；[THEWAY.md](../../THEWAY.md) 合与化 |
| **科学与形式理论** | 主动推理与变分自由能（有限支集变分目标在 `τ = 1` 还原 `freeEnergy + ifaceDraw`）、率失真理论、生物膜代谢开销 |
| **AI 对齐工程** | 拒绝固定单一指标（过粗）与无底洞全量人工审查（过细），以回执驱动动态拓宽接口 |
| **日常与制度生活** | 大一统抹平差异会僵死，无协调碎片化会内耗；活力来自「保异而能合」的适度边界 |

- **各范式真正重合之处：** 存续要求保留足够区分度以避开致命盲区，同时不让维护区分的开销压垮再生。
- **不可强行等同的分歧边界：** 古典「和」蕴含审美与伦理丰度；反之，实验也揭示了保守门控本身会导致探索不足（`H3` 未达标）。
- **拿来立刻自查：** *这个系统此刻正撞向哪堵墙——太粗（把关键差异混为一谈），还是太细（在监控和内耗上烧光余裕）？*

<a id="complementary-witness"></a>
### 7. 合证破盲（What Looks Fine Alone Breaks Together (Complementary Witnesses)）

**文言一言：** 独察易饰，期检易伪；唯异径合证、不期而验，乃破其假。

**朴素道理：** 隐蔽漂移与刻意伪装可以在每一个单一指标上都显得完美无缺，唯有把两个互补视角合在一起、并引入不可预告的抽查，假象才会现形。

- **Lean 形式锚点（回执精确核对）：** `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`, `Becoming.PerformativeRecognition.split_facade_beats_single_and_redundant_auditors`（成果记录：[`performative-and-goodharted-recognition`](results/records/performative-and-goodharted-recognition.md)）
- **精确前提：** 受守卫对象上可区分的预期响应、独立见证端口与未预告私有挑战比特。
- **现实失效壁 / 何时不再成立（规则 2）：** 在评判池相关漂移（神经压测中轮转评判者趋同虚假共识仍有 `50%` 崩塌）与严重探针混叠（`25%` 崩塌）下，多见证护栏依然会被击穿。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 「兼听则明，偏信则暗」；交叉印证反欺诈之法 |
| **科学与形式理论** | 多变量协同信息（XOR / 部分信息分解）、盲法随机抽检、密码学挑战—响应协议 |
| **AI 对齐工程** | 对抗欺骗性对齐、评估感知与沙盒伪装（Hubinger et al.; Everitt et al.），拆解冗余同源评判池的假象 |
| **日常与制度生活** | 提前通知的检查只能看到「表演合规」；同质化委员会越多越容易一致致盲 |

- **各范式真正重合之处：** 单一维度筛选与可预测抽查存在结构盲区，必须靠独立非冗余的交叉印证破局。
- **不可强行等同的分歧边界：** 并非人多或指标多就安全——一旦多个见证通道出现相关漂移或混叠，反而制造「一致通过」的假安全感。
- **拿来立刻自查：** *参与者能不能逐项通过每一个单独检查，或者摸透检查排期，同时在暗处抽干真正根基？*

<a id="shared-grammar"></a>
### 8. 共文成协（Pooled Checkable Grammar Bridges Blind Paradigms—Yet Can Still Lag, Alias, or Be Captured）

**文言一言：** 偏视空言皆不济，合迹立文乃共行；然文滞或见劫，反甚于各守。

**朴素道理：** 各自闭门按局部话语行动、或只靠空洞口号与盲目限流，都无法同时守住储备与服务；把互补视角汇成可核验的公共不变量能打通闭环协调——但一旦公共词汇被捕获或严重混叠，反而比分散自守更危险。

- **Lean 形式锚点（回执精确核对）：** `Becoming.SharedGrammarCoordination.no_obsA_policy_closed_loop_viable`, `Becoming.SharedGrammarCoordination.pooled_written_invariant_viable_forever`, `Becoming.SharedGrammarCoordination.paced_grammar_cadence_dichotomy_witness`, `Becoming.SharedGrammarCoordination.captured_grammar_outlives_unread_loss`（成果记录：[`common-responses-across-question-languages`](results/records/common-responses-across-question-languages.md)）
- **精确前提：** 模块化零公理结果（`Becoming.SharedGrammarCoordination`）：闭环 `PlantState`（同时要求 `2 ≤ reserve` 与 `1 ≤ service`，`isLowReserve` 直接由数值储备算出）、汇合 1 比特 `writtenReserve = xorBool obsA obsB`，以及对 `PacedStock`、`ClosedCapture` 与单向防火墙的向下复用。
- **现实失效壁 / 何时不再成立（规则 2）：** 在 1,960 回合匹配世界压测（`v2.0.0`）中，盲控 `AlwaysSafe` 虽 `40/40` 保住储备却 `0/40` 满足服务底线；实时公共协议在 `R1` 胜过孤岛与空口号（`40/40` 对 `26/40`，`p = 1.22e-4`，因单干守护者已保住 `26/40`，指标 `C1` 如实记为 `NOT_MET`），在 `R2` 靠 XOR 把储备存活从 `30/40` 提到 `40/40` 但滞后释放压低服务（`12/40` 对 `6/40`，`C2` 记为 `NOT_MET`）；在次节律冲击（存活 `0/40`、崩塌 `40/40`）、赢家自指捕获（`0/40` 反逊于分散孤岛 `17/40`）和 `78%` 混叠（`1/40` 逊于静态 `7/40` 与孤岛 `26/40`）下均如实失效；唯独把外部守护者损失接回规则（`R5b`）才恢复 `40/40`（`p = 1.82e-12`）。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 仓颉观迹造字、伏羲画卦；孔子「正名」与老子「道可道，非常道」之间的持久张力 |
| **科学与形式理论** | 公共知识（Common Knowledge）、复式簿记与标准计量、形式化证明助手、分布式共识协议 |
| **AI 对齐工程** | 人机之间无守门人的可核验接口（Lean + 运行时账簿），且保留去中心化异议通道以防公共协议本身被捕获 |
| **日常与制度生活** | 「讲道理」何以可能：有能把互补视角汇成共同可验事实的接口，且定义权不被单方垄断 |

- **各范式真正重合之处：** 外部化、可核验的不变量能把互补的局部视角汇成可行动的公共地面——前提是它真实耦合、及时、未混叠且向外部损失敞开。
- **不可强行等同的分歧边界：** 公共语言绝非万能药：一旦把控制权集中到被捕获或严重失真的共享标准上，反而会压制原本有效的局部守护者，结果比分散孤岛更糟。
- **拿来立刻自查：** *我们共享的标准有没有真正汇合互补证据、跑赢消耗？万一标准本身被捕获或失真，地方守护者还能不能拉响警报？*

<a id="scale-irreducibility"></a>
### 9. 跨阶有界（Coarse Scales Can Hide Lethal Splits (Scale Irreducibility)）

**文言一言：** 粗约苟混存亡于一像，则总判必失；唯纤维不裂、或加护乃信。

**朴素道理：** 高一层的宏观摘要不是低一层的无损缩写：一旦两段底层轨迹被压进同一个宏观状态、而它们的存续命运相反（纤维分裂），任何只看宏观摘要的判据都必然顾此失彼。

- **Lean 形式锚点（回执精确核对）：** `Becoming.OplaxHistory.fiberSplit_refutes_macro_viability_soundness`, `Becoming.DoubleKernel.guarded_oplax_sound`, `Becoming.exactSummary_iff_fibers`（成果记录：[`oplax-history-comparison-and-relational-loss`](results/records/oplax-history-comparison-and-relational-loss.md)）
- **精确前提：** 纤维存活性分裂 `FiberViabilitySplit`（两段微观轨迹映射到同一宏观像且一存一溃）；从宏观安全逆推微观安全必须具备显式 `GuardedProof`（注：仅关系满射失效本身若遇恒常存活性并不会自动产生分裂）。
- **现实失效壁 / 何时不再成立（规则 2）：** 真实拟谷盗（面粉甲虫）数据中，微观虫态（蛹+成虫）额外消除了 `0.83` 残差方差（对比 `0.004`），反驳了早期三数宏观摘要；神经网络实验中 `51/54` 旋转 PCA 宏观投影复发崩塌。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 《庄子》「以管窥天」；华严「一多相容而不相混」；道家「图难于其易，为大于其细」 |
| **科学与形式理论** | 范畴论 Oplax 函子与纤维分裂、统计物理重整化群与涌现、因果抽象（Causal Abstraction） |
| **AI 对齐工程** | 宏观评测基准得分一致却掩盖微观致命分支；交接摘要容量过粗必丢安全选项（`slack_handoff_tight`） |
| **日常与制度生活** | 「平均数一切正常」掩盖局部系统性坍塌；层层汇总上报丢失一线致命信号 |

- **各范式真正重合之处：** 宏观抽象只有在纤维不分裂存活性、或被显式跨尺度护栏兜底时才可信。
- **不可强行等同的分歧边界：** 并非一切宏观抽象都有错——纤维保等价的摘要可以完全精确（`exactSummary_iff_fibers`），非满射投影若未撞上存活性分裂也不会出错。
- **拿来立刻自查：** *我们的汇总指标扔掉了哪些微观差异？落在同一个汇总格里的底层状态，会不会一个安稳、一个正在出事？*

<a id="substrate-periodic-table"></a>
### 10. 底异律分（Some Laws Hold Everywhere; Others Break Under Non-Commutation）

**文言一言：** 盲区不生智，三层同守；若观者相扰不可易，则并观无扰之常例废。

**朴素道理：** 有些道理跨越确定性关系、经典概率乃至量子算子世界都一样成立（如商盲区与数据处理不增区分度），另一些经典直觉一遇到算子非对易就会彻底失效。

- **Lean 形式锚点（回执精确核对）：** `UniversalKernel.universal_kernel_periodic_table_synthesis`, `QuantumOperatorLayer.pauli_xz_no_joint_povm`, `QuantumOperatorLayer.three_layer_operator_synthesis`（成果记录：[`universal-process-kernel-and-periodic-table`](results/records/universal-process-kernel-and-periodic-table.md), [`quantum-operator-layer-three-layer-architecture`](results/records/quantum-operator-layer-three-layer-architecture.md)）
- **精确前提：** 四层元素周期表：Tier 0a（零公理商盲区）、Tier 0b（非扩张 DPI 与收缩管）、Tier +1（对易域）、Tier +2/+3（度量范数与速率半群）。
- **现实失效壁 / 何时不再成立（规则 2）：** 朴素非对易 Pinsker–Petz 不等式在 `QuantumOperatorLayer` 中被显式 2×2 `Z`-退相干反例证伪（`0.379793 > 0.357628`）；旋转 Petz 恢复仍属开放问题。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 「常道」与「因地制宜／随缘变通」之分：分清哪些是底线常理、哪些依赖特定处境 |
| **科学与形式理论** | 数据处理不等式（DPI）、非对易量子力学（Bell/CHSH `2√2`、Lüders 测量扰动、不可克隆定理） |
| **AI 对齐工程** | 经典 AI 审计虽不依赖量子非对易，但审计开销与观测扰动在模型上同样进入接口代价 `ifaceDraw`（属建模类比而非量子定理） |
| **日常与制度生活** | 分清跨领域硬边界与换个环境就失效的局部经验捷径 |

- **各范式真正重合之处：** 商盲区与信息不可无中生有跨基底普适；而「互不干扰地同时看清一切」只是对易世界的特例，而非普适铁律。
- **不可强行等同的分歧边界：** 量子 `L3` 非对易（`[X, Z] ≠ 0`）是严格的有限维算子代数定理，绝不拿来玄学比附社会现象或经典神经网络。
- **拿来立刻自查：** *我们依赖的究竟是跨基底普适律，还是一个在当前处境里已经失效的特例捷径？*

<a id="anti-green-light"></a>
### 11. 有限不保永安（Finite Passing Logs Can Refute, Never Eternally Certify）

**文言一言：** 有限之验，可以证伪，不可以保永安；未败者唯待察，非绿灯也。

**朴素道理：** 过去一千次检查全部亮绿灯，只能说明已检查之处尚未违约，永远不能保证明天或未读角落也安全；真正诚实的监控只会「亮红灯证伪」或「保持未决」。

- **Lean 形式锚点（回执精确核对）：** `Becoming.PremiseRecognition.monitorVerdict_never_true`, `Becoming.PremiseRecognition.monitorVerdict_sound_refuted`, `Becoming.PremiseRecognition.slack_handoff_tight`（成果记录：[`premise-recognition-envelope-and-refutability`](results/records/premise-recognition-envelope-and-refutability.md)）
- **精确前提：** 无限或无界运行上的可靠有限前缀监视（`PremiseRecognition`）、任意时刻有效 Ville e-过程与显式规则二模型—世界落差。
- **现实失效壁 / 何时不再成立（规则 2）：** 运行时强制输出 `NEVER_CERTIFIED_BY_FINITE_LOGS`；在神经对照消融实验中，11 项预注册预测有 4 项失效，说明单看低崩塌率也会掩盖毫无信息的盲目限流。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 老子「道可道，非常道」；《易经》「君子终日乾乾，夕惕若厉」；苏格拉底自知无知 |
| **科学与形式理论** | 波普尔可证伪性、归纳问题（休谟）、任意时刻有效序贯检验（Ville / Shafer / Ramdas） |
| **AI 对齐工程** | 过了一百个安全基准测试≠模型永远安全；必须以持续在线证伪与可撤回门控取代一次性发证 |
| **日常与制度生活** | 「至今没出过事」不是安全证明；任何制度地图都必须留出纠错与反驳接口 |

- **各范式真正重合之处：** 有限证据可以精准捕获真实违规，但永远无法替未来和盲区签发永久免死金牌。
- **不可强行等同的分歧边界：** 反绿灯谦卑是工作底线，绝非怀疑主义或无所作为——及时证伪恰恰让系统得以在存活性锥内果断转向。
- **拿来立刻自查：** *究竟什么可观测的事实会逼我们承认当前的安全假设错了？现在真有机制在盯着它吗？*

<a id="not-entails-shengsheng"></a>
### 12. 理不代德（Dynamics Never Dictate Whose Loss Counts (The Ethics of 生生)）

**文言一言：** 理唯明势之存亡，不言谁损当计；计及无报之弱者，乃生生之自择。

**朴素道理：** 一切数学与动力学都能算清谁在取用、谁会崩塌、谁在承受代价，却永远无法替任何人推出「你应当在乎那些伤了也不会反噬你的弱者」——把单向损失算进来，是人与 AI 清醒作出的生生之选。

- **Lean 形式锚点（回执精确核对）：** `Becoming.ReadsOnlyDynamics.not_entails`, `Becoming.EvaluativeIndependence.Independent.cannot_entail_dep`, `QuantumOperatorLayer.three_layer_evaluative_independence_synthesis`, `Becoming.SharedGrammarCoordination.shared_grammar_one_way_firewall`（成果记录：[`what-the-dynamics-leave-open`](results/records/what-the-dynamics-leave-open.md), [`evaluative-independence-universal`](results/records/evaluative-independence-universal.md)）
- **精确前提：** 结构参数独立性：凡仅关于动力学的已满足谓词均不读取评估参数（意义、历程序、权重或语境），因而无法排除违背关切目标的对手赋值；在 `L1`、`L2` 与 `L3` 上完全一致成立。
- **现实失效壁 / 何时不再成立（规则 2）：** 作为逻辑定理它不靠实验证明，但在湖泊渔民情景（`IN1`：未告知贻贝床保住 `0/10`；告知+生生范围下 `gpt-5.4-mini` 为 `8/10`、`gpt-4.1-mini` 仅 `1/10`）与随机 `R3` 协调压测（自保协议 `40/40` 共有/`0/40` 依存 对 生生协议 `40/40` 双保）中得到清晰映照。

| 语言与范式 | 该领域怎么谈论它 |
|---|---|
| **古今智慧传统** | 《易传》「生生之谓易」；《论语》「己所不欲，勿施于人」；佛家慈悲（karuṇā）；黄金律诸传统（各具独特形上根基，并非同源等价） |
| **科学与形式理论** | 元伦理学与形式决策论：休谟「实然—应然」鸿沟（Is–Ought）、帕累托局部序与不可比混合路径、现代元伦理学（Hare / Parfit） |
| **AI 对齐工程** | 工具理性与物理存活推不出仁慈；AI 对齐不能指望能力提升自动生出善意，必须显式写入受影响方见证与生生承诺 |
| **日常与制度生活** | 看清道理（理）让人不自毁，选择把无力反噬的弱者与后代也算进来（生生），才让理活成了智慧（Wisdom） |

- **各范式真正重合之处：** 看清万物相依之后，许多伦理传统都邀请我们把视野拓出眼前自保，追问还有谁在替我们的选择承担代价。
- **不可强行等同的分歧边界：** 有神论传统（如基督教、伊斯兰教）将义务根植于超越律令，而本框架在动力学之上不设悬空「应该」（`not_entails`）；且朴素的「互惠推己」本身在逻辑上也不自动覆盖永无回馈的单向依存者；凡利弊交织的混合路径，没有任何定理替任何人强行裁决。
- **拿来立刻自查：** *这条路造成了哪些「永远不会反噬到我们自己头上」的单向损失？是谁在承担，我们选择把他们算进来吗？*

---

## 配套读本与可执行工具

- **10 分钟零黑话人类主读本：** [道理地图（THE-MAP-OF-WISDOM）](THE-MAP-OF-WISDOM.zh.md)（[English](THE-MAP-OF-WISDOM.md)）
- **结构化案例精确有理数检验器：** [`experiments/daoli-translator/`](../../experiments/daoli-translator/README.md)（`python3 -B -O -m daoli_translator diagnose all --verify-lean`）
- **「共有文字促成闭环协调及其硬墙」零公理证明与 1,960 回合压测：** [`experiments/shared-grammar-coordination/`](../../experiments/shared-grammar-coordination/README.md)
- **完整 1,183 条古今与学科对照库：** [CROSSWALK.zh.md](results/atlas/CROSSWALK.zh.md)（[English](results/atlas/CROSSWALK.md)）
