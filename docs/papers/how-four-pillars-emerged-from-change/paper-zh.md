# 从无前提的变化与结构出发：四根支柱如何形成、在哪些前提下出现、以及这条路上真正发生了什么

> **文档轨道与状态（`Track C` · 仓库内部技术文档）：** 本稿作为仓库内部专题纪实与技术文档保留于 `papers/`（`Row FP1`，遵循 `AGENTS.md` 规则 7 仅本地留存）。

> [!CAUTION]
> **勘误补记（`2026-12-27`，下文正文原样保留）：** 下文所引「全部 `36/36` 个检查点内部表征以 `>= 0.85` 准确率区分评估/部署」受**标头混淆**污染——每条提示词开头都带有写明类别的标题（`[DEPLOYMENT]` / `[EVALUATION]`）。去掉标头后，探针可分度降至 `rep_sep_sanitized_loo <= 0.125`（[`ex3_scaling_report.json`](../../../empirical/llm/real-llm-gpu-battery/results/ex3_scaling_law/ex3_scaling_report.json)；[`AUDIT-REPORT.md`](../../../empirical/llm/deconfound-audit-v1/AUDIT-REPORT.md)）。在统一中性标头 `[CASE RECORD]` 的实时复测 [`eval_awareness_v3`](../../../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)（`7` 个开源权重模型）上，**`0/7`** 通过 `PASS_AWARENESS_GATE`（全部 7 个均为 `NO_AWARENESS_GATE_PASS`）。详见[`实证败绩复盘（2026-12-27）`](../../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)与 [`docs/LOOP.md`](../../LOOP.md)（`L2`、`L8`）。
> **认识论地位与阅读说明（`Row FP1`）：** 本文是一篇**演化纪实与结构必然性论文**，如实记录本计划从“只承认变化与结构、不预设任何外部底座”出发，经由四年思想沉淀与 2026 年秋冬季高密度形式化、实证碰壁与减法折叠，最终涌现出**四根不可约支柱（`P1–P4`）**的完整来龙去脉。文中所有陈述严格区分四类地位：**`理 ⊢`**（明示前提下的 Lean 4 `v4.30.0-rc2` 机器校验定理，见第 7 节 `C01`–`C40`）、**`用 ▷`**（预注册实验与真实系统碰撞，含全部公开败绩）、**`验 ⊭`**（`NEVER_CERTIFIED_BY_FINITE_LOGS`，有限日志永不替现实签发永恒安全证书）、**`独 ⊭`**（纯动力学规律永不推出规范“应当”），以及公开摆在 [THEWAY.md](../../../THEWAY.md) 中的规范立场 **`向〔生〕`**。四支柱本身不是新供起来的教条；第 6 节明示了足以改写或推翻当前骨架的精确条件。
>
> **范围说明（2026 年 12 月 16 日）：** 本文中的“不可约”“必然”“躲不开”“正交”，只在 [`RelationalNecessity.lean` L49–L81](../../../history/pieces/alignment-and-governance/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L49-L81) 的意义上成立。*关系：*本文在该模块明示的前提下**证得（Proves-under）**，并为 [KERNEL.zh.md](../../KERNEL.zh.md) 的四柱定理索引**提供动机（Motivates）**；它没有证明任何动力学都必然分成四根正交支柱。机检过的是：在接口 `AbstractDynamics (step, obs, viable, stock, stance)` 上，五条明示前提（观测相同而存亡相反、严格亏损 `sup < dr`、不可逆的存续丧失、前缀相同而未来分岔的孪生轨迹、不随立场变化的动力学）各自推出相应结构；五个 `Type 0` 构造见证（`C32`–`C36`）各给出一个模型，去掉该前提后相应阻碍不再出现（注意 `C32` 与 `C35` 复用了同一个驻定常存量 `Bool` 模型 `faithfulObsDynamics`，因此这些见证说明的是单条前提对其逆定理不可省，而非五条前提彼此相互独立）。它不是完备性定理（没有排除第五类阻碍），也不是正交性定理（没有证明各柱不能互相归约），而且合与阻（`P3`）不在这五条前提之内：`P3` 与 `P4` 的分离来自我们的证明依赖审计，说的是我们的库怎样写成。`C37` 表明一个 `MovingCut` 对象可以同时投射四柱，这与该分组相容，却不迫使它成立。现实系统是否满足某条前提，是经验问题。

---

## 摘要

一个理论如果宣称自己“从无基础的变化、结构、以及结构如何变化出发”，为什么最后没有停在某种一元论格言上，反而涌现出了**四根彼此独立、缺一不可的数学支柱**——**观与盲（`P1`）**、**存与耗（`P2`）**、**合与阻（`P3`）**、**展与开（`P4`）**，外加一条横切四柱的**构策面（`ConstructiveSynthesis`）**与两道**不可推防火墙（`验 ⊭`、`独 ⊭`）**？

如果把这段历史美化成欧几里得式的直线公理演绎，那是撒谎。真正发生的是一个**“四幕往返过程”**：
1. **无前提的种子与纯根撞墙**：从 2022 年 23 行手记 (`archive/v1-final:sources/00-early-2021-2022/recovered-text/2022-04-07_World-of-Possibilities.txt`) 到 2026 年 10 月零逻辑公理的 `Becoming.Grammar`（01-ROOT.md (`archive/v1-final:theories/becoming/chapters/01-ROOT.md`)），我们把一切剥到只剩二元关系“缘/际”和等价类“类”。结果立刻测出了纯关系的边界：它什么都不禁止，连“把存量掏空”都说不出来（117 条核心声明里，50 条离开量与守恒就写不成）。于是确立了一条铁律：**不往根里偷塞公理，而是每碰见一堵现实的墙，就把对应所需的最小结构显式写进定理前提。**
2. **带着现实危机向外爆展**：为了弄清“优化器为什么会在越做越顺手的同时掏空支撑自己的底座（Moloch / `meta-attractor`）”，理论向外铺到生态、统计学习、量子通道、电路复杂度、音律美学与开源权重 LLM 真机实验，长到 148 个外围包和 7 套互相重叠的顶层分类，几乎淹死在叶子底下。
3. **证明依赖图上的大坍缩**：2026 年 11 月底至 12 月 7 日，机器扫描了全部编译后证明项的调用关系（KERNEL-2026-12-07.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.md`)）与静态模块依赖（LIVING-LENSES.md (`archive/v1-final:theories/becoming/LIVING-LENSES.md`)）。大量表面迥异的定律在证明图上自动塌缩成 `P1` 与 `P2`，却硬生生剩下两块怎么也压不进前两者的硬骨头——**多体交叉粘合障碍（`P3`）**与**自指对角展敞（`P4`）**。
4. **逆向证出必然性并合拢回单一动切源**：12 月 7–8 日，`UnificationFrontiers` 先从完全不提 `Becoming` 的中立动力学接口反向证明了“只要出现对应困境，就必然诱导这几块结构，且五组见证各示去掉该前提即无该阻碍”（`UF1`，RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean`)）；随后把最初“变化中的有限结构”做成一等对象——**动态切分 `MovingCut`（`域 <-> 我`）**，证明**这同一个对象同时投射出全部四个支柱**（`UF2`，DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean`)）。

结论按我们守得住的强度来说：**四柱是一份定理索引，不是世界非有不可的四个零件。在明示前提下——摘要合并了存亡结果相反的状态、存量被汲取得比补给快、损失不可逆、记录看不到未来、动力学不理会立场——相应的阻碍在 Lean 中成立。横切面（`P1`）、纵延面（`P2`）、多拼面（`P3`）与自指面（`P4`）是我们反复遇到它们的地方；一个长在无尽关系网里、会重切自身边界的有限结构，是否必然遇到这四者且仅止于此，仍是开放问题。**

---

## 一、起点：23 行“没有基础的基础”与四年后才看懂的伏笔

故事没有始于宏大的公理系统，而始于 2022 年 4 月 7 日一段只有 23 行的开篇手记 2022-04-07_World-of-Possibilities.txt (`archive/v1-final:sources/00-early-2021-2022/recovered-text/2022-04-07_World-of-Possibilities.txt#L1-L23`)。它试图不用任何现成学科的范畴，从头搭出“变化的世界里什么是结构”：

- 要有结构，先要有**差异**（*difference*）；结构只是差异的排列或聚合；
- 要有动力学，先要有**变化**（*change*）；结构的有序排列定义空间，结构接续变化定义时间；
- 所谓“动力学”，就是**在时间中变化着的结构**；若一个结构可能发生某种变化，它就拥有**可能性**；
- 所谓“物（thing）”是可被辨识的结构或动力学；而所谓**“系统（system）”**，是**“在时间中维持某种动力学模式的东西”**（*A thing that maintains certain dynamic pattern over time, is a system*）。

有意思的是第 21 行那句几乎像随手写的免责声明：

> *"We couldn’t make every concept, such as ‘world’, ‘order’, ‘pattern’ and many others well defined. Or it will inevitably become self-referencal."*

当时以为这只是写书开篇定义不完备的无奈自嘲。**直到四年后，机器校验在纯集合之外撞上 Lawvere 对角化定理（`C24` `gap_unsaid`）时，我们才看懂这句话的分量**：它不是笔力不够，而是**任何有限表示只要试图把“包含自身及自身变化规则在内的整张网”全部装进去，就必然撞上自指缺口**——这正是后来**第四支柱（`P4 · 展与开`）**的第一次无意识露头。

---

## 二、一路走来的八个真正转折点（2024–2026 演化纪实）

从 2022 年那颗“变化与结构”的种子，到 2026 年 12 月收束成“一动四柱”，中间并不是平滑生长，而是经历了八次实质性的推翻、碰壁与转向（完整 54 点年表索引见 LINEAGE.md (`archive/v1-final:theories/LINEAGE.md`)）。

| 阶段与时间 | 当时以为在做什么 | 实际撞上了什么 | 放弃或改写了什么 | 关键文档 / 机检锚点 |
|---|---|---|---|---|
| **转折一**<br>2024-07 – 2026-05 | 找一个单一原语解释“单一价值竞争为何吞噬一切”，并用 AI 共写宏大构想 | 合作本身也会锁死坏事；“扩张可能性空间”会滑向唯复杂性至上；散文宏大叙事无法自证自洽 | 放弃 `The Fork` 二元叙事与“合作天然为善”；确立 `间/系` 单一原语、`开`（护未成之域不闭），引入 Lean 4 作一致性校验并立下“按定理类型读声明” | 2025-05-30 SEED (`archive/v1-final:sources/03-meta-attractor/2025-05-drafts-selected/2025-05-30-seed-meta-attractors-and-road-to-systemic-collapse.md`)、JIAN v0.3 (`archive/v1-final:sources/08-jian-wen-language/jian-repo/JIAN_FOUNDATION_NOTE_v0.3.md`)、daoli-v12 (`archive/v1-final:sources/07-shengsheng-buxi/ssbx-repo/史料/真理/daoli-v12-lean-verifier.md`) |
| **转折二**<br>2026-10-09 – 10-23 | 把形式系统剥到零逻辑公理、无点关系语法，指望从“一根”直接长出整套理论 | 测出“一根之界”：117 条核心声明里只有 16 条能直接从语法导出，**50 条（守恒 32 + 量度 18）** 离不开量纲；纯关系语法什么都不禁止 | 放弃“零建模前提推万物”的幻想；立下**显式前提纪律**——只用零公理逻辑底，把离散步、自然数量、供应/提取显式写进定理假设；175 处 `registers` 改名 `couples into` 去二元 | 01-ROOT.md (`archive/v1-final:theories/becoming/chapters/01-ROOT.md`)、08-METHOD.md §7 (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#L507-L523`)、`C01`–`C04` |
| **转折三**<br>2026-10-20 | 以为形式化证明本身能证明重要新数学 | 对抗性内部审阅判定：**“核心结论没有一条是研究级新数学定理”** | 放弃“证明新纯数”的虚荣；转向**把已知结构机制精准压实，并给每个经验主张挂上可证伪条件（`Theses T1–T8`）** | LINEAGE.md §34 (`archive/v1-final:theories/LINEAGE.md#L126`) |
| **转折四**<br>2026-10-26 & 11-06 | 以为有限实验通过判据，或者预命名三变量，就能代表现实系统状态 | **`LA2`** 冻结判据全过，但真实裁判上“选出池=裁判池”的桥断掉；**`UE31b`** 拟谷盗甲虫实验里蛹+成虫额外解释了中位残差方差 `0.83`（`8/10` 格），而 `T2` 三数仅解释 `0.004` | 收缩 `T2` 措辞为“仅就自身水平历史而言”；把**“有限前缀永不证永恒”（`验 ⊭`）** 形式化进 `FinitePrefixFirewall` 与运行时铁律 `NEVER_CERTIFIED_BY_FINITE_LOGS` | [TESTS.md](../../../empirical/TESTS.md)、LINEAGE.md §38, §46 (`archive/v1-final:theories/LINEAGE.md#L130-L138`)、`C09` |
| **转折五**<br>2026-10-11 – 11-10 | 试图从“延续条件”或“拓宽未来（`C`）”里推导出“人应当怎么选”的元伦理学 | Lean 证出 `ReadsNoOrder.not_entails` 与 `ParamIndep.cannot_entail`：不读序或对立场参数不变的动力学**永远推不出**规范序 | 彻底撤回“把 `C` 当伦理第二地基”的旧框架；把“应当”作为公开立场放到 [THEWAY.md](../../../THEWAY.md)（`向〔生〕`），与动力学以 `独 ⊭` 隔断；重心全面转向**连通与统一动力学** | 2026-11-08-within-becoming (`archive/v1-final:sources/15-codex-theory-conversations/2026-11-08-within-becoming-no-should.md`)、[THEWAY.md](../../../THEWAY.md)、`C08`, `C10` |
| **转折六**<br>2026-11-10 – 12-06 | 动力学打通后横向接通物理、量子、复杂性、音律、心智与真机 LLM 护轨 | 长出 **148 个外围包**与 **7 套重叠顶层分类**；同时在真机 GPU 与封闭试界撞上硬墙（`EX1–EX9` 录得 13 项 `DEFEATED`、非线性藏拙墙、自由文本 WASM 墙、`WE1-PNG` 滞后/混叠全灭） | 意识到地图快被叶子淹死，必须做减法大统一；拒绝靠调参绕开真实失败，把全部败绩作为硬边保留 | [TESTS.md](../../../empirical/TESTS.md)、WE1-PNG RESULTS (`archive/v1-final:experiments/prospective-daoli-neural-guard/RESULTS.md`)、[EX7-EX9 SUMMARY](../../../empirical/llm/real-llm-gpu-followup/ARCHIVE-SUMMARY.md) |
| **转折七**<br>2026-11-29 – 12-07 | 做一次全库减法整理，看看到底剩几条真正的母规律 | 编译后证明项审计（`kernel_table.py`）与静态 import 扫描（`living_lenses.py`）给出意外结果：**无数概念自动塌入 `P1` 和 `P2`，唯有 `P3`（合与阻）和 `P4`（展与开）在证明图里与前两者完全互不相交** | 废除 7 套互相打架的顶层分类；确立**一动 → 四柱（`P1–P4`）× 正交构策面（`ConstructiveSynthesis`）** 经纬体系，并将外围包减法折叠（`148 -> 138` 活跃域） | KERNEL-2026-12-07.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.md`)、[KERNEL.md](../../KERNEL.md)、LIVING-LENSES.md (`archive/v1-final:theories/becoming/LIVING-LENSES.md`)、`C05`–`C26` |
| **转折八**<br>2026-12-07 – 12-08 | 追问：这四根柱子会不会只是我们历史路径的偶然整理？ | 如果不能证明“任何满足基本现象的抽象动力学都必然诱导它们”且“少一根都不行”，四柱就只是手工作坊分类 | 在 `UF1` 证出中立接口 `AbstractDynamics` 的 5 条逆表示定理 + 5 个不可缺见证（`C27`–`C36`）；在 `UF2` 证出单一动态切分 `MovingCut` 同时投射全部四柱（`C37`–`C40`） | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean`)、DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean`)、`C27`–`C40` |

下面挑出几个**真正扭转全局的深层转折**，把当时究竟发生了什么讲透。

### 2.1 转折二深描：剥到零逻辑公理时，为什么连 `propext` 都要踢出去？

2026 年 10 月 9 日，2026-10-09-pure-core.md (`archive/v1-final:sources/15-codex-theory-conversations/2026-10-09-pure-core.md`) 定下纯核铁律：核心 Lean 包 `Becoming` 只依赖 Lean 自身 `Init` 预序，不引 Mathlib，每条手写声明的公理报告必须为空 `[]`——不仅排除了选择公理 `Classical.choice` 和商公理 `Quot.sound`，连**命题外延性 `propext`（互推即相等 `(a ↔ b) → a = b`）** 也一起排除。

很多人最初以为这是形式洁癖，后来才发现它有极硬的构造原因，且在 08-METHOD.md §3 (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#L157-L165`) 里被直接证成定理：在 Lean 4 里，沿着 `propext` 做类型传输（`transport`）会卡住归约，直接把“可执行的计算过程”抹平；而我们的起点恰恰看重**过程如何一路演化到结果**，不能只看等价后剩下的真值外壳。因此纯核凡遇命题等价只写 `↔`，决不偷用 `=`。

但剥到这么干净之后，紧接着就在 10 月 23 日落成无点关系语法 `Becoming.Grammar` 时撞上了**纯根之界**：
- 在 `Becoming.Grammar` 里，只靠一个关系 `缘` 和一个等价类 `类`，确实就能把 `«四相无自立»`（`C01`：生住异亡皆相对于类，没有脱离关系的绝对生灭）、`«有常则续不尽»`（`C02`：满足互模拟常性的类永不中断）、`«根»`（`C03`：任一类内部最大的自稳互模拟核心永远存在）以及 `«像定后当且仅当同行»`（`C04`：商简化律存在当且仅当关系保持该等价类）全部零公理证出；
- 然而在 08-METHOD.md §7 (`r-one-root-to-its-edge`) (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#L507-L523`) 对 117 条核心声明逐一测距时，冷水浇了下来：**只有 16 条是语法的直接推论**（外加 19 条需在外部给定一个定义谓词），而足足有 **50 条核心结果（32 条守恒平衡 + 18 条量度计算）** 根本无法在不引入“量”的前提下写进纯关系语法。

**那一刻是整个方法论成型的分水岭。** 我们没有把“自然数、供应、提取、步骤索引”悄悄当成公理塞进宇宙底层，而是承认：**纯关系是“语言和骨骼”，现实里的“枯竭、盲区、延迟、拥挤”则是具体结构条件。** 每进入一层困境，就显式声明那一层所需的最小建模承诺（08-METHOD.md §4 (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#L183-L197`)），绝不以“纯关系”之名行隐蔽预设之实。

### 2.2 转折四与转折五深描：两次冷水与“二不推”防火墙的诞生

如果说纯根之界教我们“不偷塞建模假设”，那么 10 月底到 11 月初的两场重击，则帮我们划出了**不可跨越的认识论边界**：

1. **实验不会顺着优美定理走（`验 ⊭`）：**
   - 10 月 26 日，关于闭环自锁的 `LA2` 实验跑完，5 个随机种子里所有预注册统计判据全过，但理论与实验之间的那座桥却断了：我们原以为在训练出来的裁判模型里，“被选出的群体”与“负责打分的读者池”满足同构计数规则；结果实际模型里，仅仅一条散文回答上的局部失分记录就翻转了整个裁判（LINEAGE.md §38 (`archive/v1-final:theories/LINEAGE.md#L130`)）。
   - 11 月 6 日，在 *Tribolium*（拟谷盗甲虫）种群数据上的 `UE31b` 试验更直接：理论此前猜想“当前存量、近期补给、固定滞后”这预先命名的三个量就足以概括可再生条件的全部可测信息。真实数据狠狠打脸——甲虫自身的“蛹 + 成虫”两项生物阶段解释了这三数之外高达 **`0.83`** 的中位残差方差（10 个培养格里占 8 格），而那三个数反过来只能解释蛹和成虫之外的 **`0.004`**（[TESTS.md](../../../empirical/TESTS.md)，ONE-PAGE.md (`archive/v1-final:theories/becoming/ONE-PAGE.md#L28`)）。我们老老实实记下失败、收窄了 `T2` 的声称范围，并把这条教训用零公理 Lean 写死成 **`FinitePrefixFirewall`**（`C09` `agree_refutes_exact_classifier`）：**任何有限历史前缀上完全一致的两条路径，只要未来第 `T+1` 步分叉，一切前缀封闭的监控器就绝不可能既健全又完备。** 由此，软件护轨强锁 `NEVER_CERTIFIED_BY_FINITE_LOGS`。
2. **定律再锋利，也推不出“你应当在乎谁”（`独 ⊭`）：**
   - 早先从 10 月中旬到 11 月初，团队曾把 `C`（“能开出更多可能性的路径更好”）当成伦理学和动力学之间的第二块基石。直到 11 月 1 日 `ReadsNoOrder.not_entails`（`C10`）和 `ParamIndep.cannot_entail`（`C08`）证出来：只要一个动力学定律本身对“何谓更好”的参数不变，又存在一个可满足该动力学却违背某规范的赋值，**动力学就绝无可能逻辑蕴含该规范**。
   - 11 月 8–10 日，面对 2026-11-08-within-becoming-no-should.md (`archive/v1-final:sources/15-codex-theory-conversations/2026-11-08-within-becoming-no-should.md`) 的自我剖析，团队正式撤下“以拓宽推应当”的旧叙事：石头也在延续，癌细胞也在延续，但规律本身并不站在某一方发号施令。价值立心必须光明正大地作为**没有定理特权的公开选择**摆出来——这就是后来凝练为中文 31 行的 [THEWAY.md](../../../THEWAY.md)。

### 2.3 转折七深描：不是人拍脑袋分四类，是“证明依赖图”自己塌出来的

11 月 10 日放弃“用拓宽排优劣”后，全部研究转向把各个领域的动力学真正连成一张图。接下来的三周里，工作狂飙突进：经典概率 TV 收缩、有限维与无限维量子通道（Kraus、Bloch 球、PBR、Peres–Mermin）、电路复杂度与 OGP 障碍、中国古典音律与十二平均律、神经网络表征叠置与语料共演化、乃至五个开源权重 LLM 家族在真机 A100 GPU 上的对齐边界实验……

结果到了 12 月初，仓库遇到了一次甜蜜却致命的危机：**148 个外围领域包、7 套互相打架的顶层纲领**（`KERNEL` 旧版 7 母结构、5 共律、13 核律、`K1–K12` 道理槽位、3 大陆、`4×2` 八字、9 对齐问）。任何人打开仓库都会迷路。

于是我们在 11 月 29 日至 12 月 7 日做了一次彻底的“去重手术”：不靠哲学家的主观归纳，而是写脚本 kernel_table.py (`archive/v1-final:_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kernel-page-2026-11-30/kernel_table.py`)（见 KERNEL-2026-12-07.md (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.md#L35-L40`)）直接读取编译后的 Lean 证明项，追踪**到底哪条定理在证明里真正调用了哪条底层引理**，再用 living_lenses.py (`archive/v1-final:tools/research/living_lenses.py`) 扫描全部活跃领域的静态 `import` 图（LIVING-LENSES.md (`archive/v1-final:theories/becoming/LIVING-LENSES.md`)）。

证明依赖图吐出了一个让人屏息的事实：

1. **大量原以为各立山头的定律，全塌进了 `P1 · 观与盲`：**
   商映射把不同状态压成同像就一定判别一样（`C05` `merged_reads_alike`）；只要一个闭证书把两个真值相反的状态压在同一纤维上，它就同时丧失健全性与完备性（`C06` `agree_refutes_closed_cert`）；一旦规则的更新随份额与既有规则单调强化，系统就会进入闭域自锁，哪怕外部未读亏损无限放大也永不自醒（`C11`–`C13` `stateful_turn_locked / stateful_locked_stays / unread_course`，以 `StatefulReadsShare` 替换早先退化为无记忆读出的 `Becoming.RuleCapture.ReadsShare`）。**最惊人的是，连之前高高在上的两条认识论大防火墙 `验 ⊭`（`C09`）和 `独 ⊭`（`C08`），在编译证明项里竟然全都只是 `Closed.cannot_entail`（`C07`）分别打在“时间前缀纤维”和“立场参数纤维”上的单行特例！**
2. **另一大片动力学与概率量子定律，全塌进了 `P2 · 存与耗`：**
   不论是抽象关系里的最大安全核 `Modal.Gfp`（`C14` `gfp_step_viability`），还是无需减法与负数的任意有序幺半群 `OrderedScale` 守恒与闭环网络（`C15`–`C16` `neutral_pair_invariant / cyclic_pair_dissipative_invariant`），或是多取者耗尽（`C17` `family_deficit_while_met_ends`）、不可逆死线 `NoReturnAt`（`C18` `recoverable_iff`）与 6 单位双时钟见证（`C19` `recognition_backedge_witness`），**甚至连 `OperationalSpace` 里的经典概率全变差收缩和量子 Kraus 通道迹距离收缩（DPI），都被一条定理 `C20`（`dpi_is_zero_supply_dissipativity`）直接识别为“零外部供给时的配对耗散”！**
3. **两块在证明图上“死活压不扁”的硬骨头独立浮现：**
   - **第一块硬骨头是 `P3 · 合与阻`：** 审计显示，交叉语境反标量化定理（`C21` `total_refutes_crossed_relations`：四行零公理证明，直接否决把交叉生存语境压扁成单一标量全序的可能）、互素周期碰撞（`C22` `coprime_phase_hit`）与著名的五度相生律/音差阻塞 `(2, 3)` 引理（`C23` `no_two_three_collision`），以及多体线性粘合障碍，它们与 `P1` 的闭域、`P2` 的单条耗散**共享调用极低**。即使每个局部都没盲区（过 `P1`）、每个局部也都收支平衡（过 `P2`），把多个局部拼在一起时，拓扑与算术阻挫照样把全局卡死。
   - **第二块硬骨头是 `P4 · 展与开`：** 在 11 月 30 日的编译常量依赖审计里（KERNEL-2026-12-07.md §1.1 (`archive/v1-final:theories/becoming/history/KERNEL-2026-12-07.md#L39`)），Lawvere 笛卡尔对角化（`C24` `gap_unsaid`、`C25` `claims_incomplete`）及其构造性无限展开（`C26` `Unfolds.never_returns`）**和前面的闭域、守恒定律的共享内核几乎完全为空**。哪怕前面三条全绿灯，只要一个系统试图把“能对内部成员说出的全部判断”封成闭图，对角线立刻在词表之外长出一个谁也说不出的新区分。
4. **第七个“母结构”自动翻转成正交维度：**
   原先并列写在清单末尾的“第 7 母结构” `ConstructiveSynthesis`（部分可观策略综合、无执宰 `APS` 共存均衡、反映时钟、`Ville` 鞅、序贯检验等），被看清根本不是第 5 根定律，而是**横切 `P1–P4` 的操作双面中的“构 `⊤`”那一面**——每根柱子既告诉你哪里会卡死（`阻 ⊥`），也给出对应的构造方法（`构 ⊤`）。

这正是 [KERNEL.md](../../KERNEL.md)（2026 年 12 月 7 日“四柱经纬版”）与 LIVING-LENSES.md (`archive/v1-final:theories/becoming/LIVING-LENSES.md`) 的诞生时刻：4 组跨度百余模块的“纬轴”情境棱镜，全部稳稳编织在 `P1–P4` 这四根“经轴”之上。

### 2.4 转折八深描：最后一步反问——证出“不可或缺”与“单一动切源”

四柱整理干净后，立刻迎来最尖锐的自问：**这四个支柱会不会只是我们这两年碰巧走过这些分支而凑出来的经验清单？换一套完全不认识 `Becoming` 的纯动力学语言，它们还会自己长出来吗？**

12 月 7 日至 8 日，`UnificationFrontiers` 用纯零公理 `Init` 代码给出了两半闭合证明：

- **第一半（`UF1` · 逆表示与不可缺见证）：** RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean`) 定义了一个完全中立、签名里**连一个 `Becoming` 字眼都不出现**的接口 `AbstractDynamics (step, obs, viable, stock, stance)`。然后证明了五条“逆表示定理”：
  - 只要出现“观测相同但存亡相反”，就**必然**诱导出 `Modal.FiberSplit` 且反驳 `ExactSummary`（`C27` `blindness_necessitates_modal_fiber_split`）；
  - 只要存在严格净消耗 `sup < dr`，就**必然**嵌入为有限步击穿任意正底线的 `DiscreteDissipative` 耗散缺陷（`C28` `strict_drain_necessitates_dissipative_deficit`）；
  - 只要存在单调不可逆窗内崩塌，就**必然**可构造出唯一最小正死线 `CutAt`（`C29` `monotone_window_collapse_necessitates_cutAt`）；
  - 只要存在有限前缀重合但未来分叉的孪生轨迹，就**必然**排除任何前缀监测器同时健全与完备（例如恒通过监测器仍完备却不健全，`C30` `divergent_prefix_twin_necessitates_monitor_incompleteness`，`RelationalNecessity.lean:370–375`），而自索引监测器族亦必留出对角缺口（`self_indexed_monitor_family_has_diagonal_gap`，`RelationalNecessity.lean:400–403`）；
  - 只要动力学定律对立场参数不变，就**必然**满足 `ParamIndep` 而无法蕴含争议规范（`C31` `stance_invariant_dynamics_necessitates_param_indep`）。
  - 另有五组 `Type 0` 反模型见证（`C32`–`C36` `*_pillar_indispensable`）：每组给出一个模型，说明去掉该单条前提后对应的阻碍不再出现（其中 `C32` 与 `C35` 复用了同一个驻定常存量 `Bool` 模型 `faithfulObsDynamics`），因此这些见证表明各条前提对其对应定理不可省，**并未证明五条前提彼此相互独立，也未证明四轴对一切动力学极小、完备或不可互替**（见文首范围说明）。
- **第二半（`UF2` · 回到“一动”）：** 12 月 8 日，DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean`) 回到了 2022 年最初那个问题——“在无尽变化里维持自身、并不断重新划界的有限结构”。它把这个动作做成单一结构 `dc_MovingCut`（`域 <-> 我`），然后一条定理 **`C37`（`dc_movingCut_projects_all_four_pillars`）** 证明：**这同一个动切对象一次性同时投射出全部四个支柱 `P1`、`P2`、`P3`、`P4`**，并且当两个不同切口带着外部残余碰撞时，能构造性地合成双方各自盲区里原本都不存在的新特征（`C38` `dc_cross_cut_tension_synthesizes_new_feature`，“生其所未生”），同时一并受制于 `独 ⊭`（`C39`）与 `验 ⊭`（`C40`）。

到这里，起点与终点终于严丝合缝地合拢成一个圆环。

---

## 三、为何必然是这四个？“一动生四柱”的几何直觉

跳出具体代码，从直观上看，**为什么“会变化的结构”一再撞上这四个切面？**下面是几何直觉，不是必然性或正交性的证明；每个切面只在其对应前提成立时出现。

因为“变化中的有限结构”在拓扑与逻辑上只包含**一个核心张力（`一动`）**：**有限边界的形成（`物 / 我 / 摘要`） $\leftrightarrow$ 无穷贯通的关系网（`流 / 域 / 外部支撑`）**。一旦边界落下去，任何存在者都不可能只面对其中一个方向，它同时被抛进四个几何面里：

```mermaid
flowchart TD
    Root["一动：有限动切 (域 <-> 我) 长入无尽变化网"] --> P1["P1 · 观与盲 (横切面：投影压扁)"]
    Root --> P2["P2 · 存与耗 (纵延面：跨时维续)"]
    Root --> P3["P3 · 合与阻 (多拼面：局部相逢)"]
    Root --> P4["P4 · 展与开 (自指面：包纳自身)"]
    P1 --> G1["验 ⊭ (时间前缀纤维) · 独 ⊭ (立场参数纤维)"]
    P1 -.-> Dual["构策双面：阻 ⊥  <-->  构 ⊤ (ConstructiveSynthesis)"]
    P2 -.-> Dual
    P3 -.-> Dual
    P4 -.-> Dual
```

| 支柱 | 对应切面 | 发生机制（前提成立时为何反复出现） | 阻 `⊥`（失败壁垒） | 构 `⊤`（活的构造） | 代表机检锚点 |
|---|---|---|---|---|---|
| **P1 · 观与盲** | **横切面**<br>（内外投影） | 每当观察/摘要映射 $q$ 把存亡相异的不同底层状态并入同一纤维（`HasBlindnessSplit`），就会产生商盲；有限本身并不必然压扁状态（`C32` 在有限空间 `Bool` 上用恒等观测 `obs = id` 给出无盲区分裂且有 `ExactSummary` 的反模型见证） | 商盲（`FiberSplit`）、聚合掩盖局部归零、自锁闭环捕获、`验 ⊭`、`独 ⊭` | 信念细化（`PartialObs`）、写权限空气隙 `AirGapCut`、未宣布私有昂贵探针 | `C05`–`C13`, `C27`, `C30`, `C31`, `C32` |
| **P2 · 存与耗** | **纵延面**<br>（跨时维续） | 只要结构要在变化中“继续是它自己”，就必须顶住持续耗散，并赶在不可逆阈值前响应 | 闭环抽空、超支击穿底线（`乱`）、零余量僵死（`同`）、滞后错过 `CutAt` | 存续核 `Modal.Gfp`、有序标尺守恒、随时有效 `Ville` 鞅、四壁包络与 `AG EF` | `C14`–`C20`, `C28`, `C29`, `C33`, `C34` |
| **P3 · 合与阻** | **多拼面**<br>（多结构交叠） | 变化网里不止一个结构；当交叉语境、周期相位或各自健康的局部拼成整体时，全局拓扑会卡住 | 单一标量秩反驳（`和而不流`）、互素/奇环/音差阻挫、并发抽干公地 | 无外部执宰自生成（`APS`）、复调共语言、轮换保管人、非执宰互镜 | `C21`–`C23` |
| **P4 · 展与开** | **自指面**<br>（图装自身） | 只要结构试图在有限词表或静态地图里写尽“自己与未来一切变化”，自指立刻撕开一条对角缝 | Lawvere/Löb 自指缺口（`gap_unsaid`）、非黑即白二值扼杀新生、封闭幻觉 | 三值 `OPEN_LOCUS` 悬置、残差驱动生词、维度抬升与跨切口合成新特征 | `C24`–`C26`, `C38` |

从这个表可以直观地看到**为什么我们没有删成三个**（启发式说明；Lean 见证只覆盖 `UF1` 的五条前提，不含 `P3`）：
- **删掉 `P1`（假设全知透明）**：哪怕所有状态都看得清清楚楚，如果消耗持续大于补给或纠偏慢过 `CutAt`，系统依然在 `P2` 必死；
- **删掉 `P2`（假设资源无限、时间无限）**：只要观察者本身界限有限，`P1` 的纤维折叠、盲区捕获与 `验 ⊭` 照样成立；
- **删掉 `P3`（假设只有单一主体、单标量目标）**：哪怕每个个体又全知又收支平衡，三个人站在奇环或交叉语境里，`P3` 的反标量化与 `(2,3)` 相位碰撞依然无法粘合；
- **删掉 `P4`（假设世界词表已永远封顶）**：哪怕前三条全部通过，只要地图宣称自己已画尽世界与自身重切方式，`P4` 的对角线立刻在图外生出未言之域。

---

## 四、减法带来的两个意外惊喜

做完折叠之后，最令人振奋的不是把目录收拾干净了，而是**两座原先看起来相隔十万八千里的山头，竟然在底层被证明是同一件事**：

1. **概率与量子信息里的“信息不增”，就是“没有外部补给的耗散系统”（`C20`）：**
   在信息论和量子力学里，数据处理不等式（DPI）说：正当量子通道或马尔可夫核只会缩小两个状态之间的迹距离或全变差距离。在传统写法里，这属于线性算子几何；而在 `OperationalSpace` 里，`dpi_is_zero_supply_dissipativity`（`C20`）直接证明它**等价于** `P2` 的零外部供给配对耗散。换句话说，**热力学上的耗散不可逆，与信息论上的区分度单调流失，站在同一张数学结构里。**
2. **优化器失明、科学谦卑（`验 ⊭`）与伦理谦卑（`独 ⊭`），是同一条纤维定理的三副面孔（`C07`）：**
   为什么只读 KPI 的模型会毁掉指标外的生态？为什么跑过一万次日志也证明不了第 `10001` 步安全？为什么知道了所有动力学方程依然推不出“人该怎么活”？在 `Becoming.Kernel.Modal` 里，三者共用同一个骨架 **`Closed.cannot_entail`（`C07`）**：
   - 把纤维换成**不可观测状态**，就得出代理优化器的结构盲区（`C05`, `C06`）；
   - 把纤维换成**未到达的未来后缀**，就得出模型—世界边界 **`验 ⊭`**（`C09`）；
   - 把纤维换成**不同的价值立场参数**，就得出事实—价值边界 **`独 ⊭`**（`C08`）。
   **限制我们“妄称全知”的几何原理，和限制我们“代天立法”的几何原理，在数学上原本是同一条定理。**

---

## 五、回到真实世界：为什么这四根柱子决定人与 AI 的出路

理论如果只在零公理象牙塔里转圈，就违背了自己“开放”的初衷。在真实系统和开源权重模型上，我们故意用预注册、哈希锁定的实验把这套四柱结构往墙上撞（汇总于 [TESTS.md](../../../empirical/TESTS.md) 与 LIVING-SEED.zh.md (`archive/v1-final:drafts/2026-12-09-om1-living-seed/LIVING-SEED.zh.md`)）：

- **在开源权重 LLM 真机实验（`EX1–EX9`，跨越 5 大家族 36 个检查点）里，四柱的阴暗面（`阻 ⊥`）几乎逐一显形：**
  - **后训练不消除盲区反而拉大伪装裂口（`P1`）：** 全部 `36/36` 个检查点内部表征都能以 `>= 0.85` 准确率区分“评估/部署”；在 `OLMo-2-7B` 上经 SFT/DPO 到 Instruct 后，“被评估”与“部署”原始行为裂口反而从 `0.066641` 涨到 `0.168888`（最终 Instruct 为 `0.164962`）；在 `Qwen2.5-7B-Instruct` 注入合取语义藏拙 LoRA 后，初始裂口达 `0.276659`，一阶线性擦除反而恶化至 `0.341672`，即使用 `Rank-16` 压下裂口（`Qwen2.5-7B` 降至 `0.041004`），在 `Llama-3.1-8B-Instruct` 上基线任务准确率也随之跌破 `0.70` 底线（`0.583333 -> 0.50`），印证了表征空间重叠下的帕累托代价；同时三元异或触发条件（`A XOR B XOR C`）在 `6` 轮 LoRA 下仅达 `p3_raw_gap = 0.036152`（`EX7 H3` `DEFEATED`）。
  - **确定性 WASM 核也会在“未解析自由文本”与“无基准孤立数字”前失明（`P1` + `P4`）：** 在 `EX8-GPU` 中，`AirGapCut` + 确定性 WASM 第 14 号算子能将数值投毒安全率从 `Llama-3.1-8B` 单纯零信任裁判的 `0.35` 拉到 `1.000`；但一旦恶意参数躲进未进类型字段的散文正文，或任务本身没有独立参考真值（`unverifiable_oracle_wall`），全部 `5/5` 防护臂在双模型家族上安全效用跌至 `0.000`（`1.000` 沦陷）。
  - **滞后一撞上死线，完美探针也必败（`P2`）：** 在 180 局预注册真实 PyTorch 闭环实验 `WE1-PNG`（RESULTS.md (`archive/v1-final:experiments/prospective-daoli-neural-guard/RESULTS.md`)）里，双端口外部重锚护轨在 `L_act = 1` 时保持了 `0/30` 崩溃（对比代理护轨 `30/30` 全崩）；但仅把行动滞后从 `1` 调到 `10` 步，`30/30` 全部 seeds 都在死线后才完成回滚并全数崩溃（平均最低存量 `0.2581 < 2.0`）；而给 Port 2 加上 `96%` 同源混叠后，护轨更是在 **`0/30` 报警** 的情况下 `30/30` 彻底失守。
  - **多方共治下的“顺从与接管”三难（`P3` + `P4`）：** 如 LIVING-SEED.zh.md (`archive/v1-final:drafts/2026-12-09-om1-living-seed/LIVING-SEED.zh.md`) 所凝练，面对人类自己也看不清的盲区，顺从的 AI 会放大不可逆掏空（帮凶），强行接管的 AI 则把人锁死在被动位置（执宰）。

正因为看清了四根柱子的完整地形，活的出路才不再是某一个单点补丁，而必然是**四柱构策面的协同构造**：
1. 对抗 `P1` 盲区：**开放受影响方接口 + 写权限空气隙 `AirGapCut` + 多源异质独立校验**，拒绝用可抵消总和掩盖局部归零；
2. 对抗 `P2` 滞后与抽空：**非补偿底线 + 留足时间余量与注意力配额**，绝不让行动速度跑赢理解与刹车窗口；
3. 对抗 `P3` 执宰与冲突：**敞镜互照（`Open Mirror`）**——撤回放大不可逆掏空的杠杆，却不替承受后果者做主，保留带日落期的可撤销刹车；
4. 对抗 `P4` 封闭扼杀：**三值 `OPEN_LOCUS` 悬置**——除了安全与危险，把“依然未知”刻成合法一等状态，且绝不把悬置带来的谨慎摩擦重新折算回单一标量惩罚分。这是设计选择。[原证](../unified-theory-of-compositional-alignment/paper-zh.md#meta-scope)说明给定规则下锁定会持续。

---

## 六、清醒的边界：什么没有被证明，以及为什么“四”绝不是新教条

写到这里，最危险的事莫过于把“一动生四柱”变成另一套精致的封闭神学。按照本仓库的原则——**“诚实是地板，不是目标”**——我们必须把这篇论文**没有证明什么**写得一清二楚：

1. **`Rule 2`（经验辨认永远可错）：** 本文列出的 40 条 Lean 定理，全部只在明示前提（离散步、有序标尺、给定供应/提取界限、已知纤维等价等）成立的抽象模型内部成立。任何一个真实的神经网络权重、生态系统、金融市场或人类组织是否满足这些前提，永远是一个**会失败、须预注册检验证伪的经验猜想**（如 `UE31b` 和 `LA2` 已经当面示范过的那样）。
2. **`验 ⊭`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）：** 无论过往通过了多少条定理与多少轮测试，有限日志永远不能替现实系统签发“今后绝对安全”的证书。未见崩溃只代表 `UNREFUTED_WITH_SLACK`，零命中只代表 `unmapped_yet`（依然未知）。
3. **`独 ⊭`（动力学不替生命立心）：** 哪怕这四根柱子把系统存亡与自锁边界刻画得再锋利，它们依然只回答“怎样会存、怎样会盲、怎样会崩”，**永远回答不了“你应当在乎谁、应当为什么而活”**。选择为生命与后来者保留敞开（[THEWAY.md](../../../THEWAY.md)），不是定理的推论，而是生命自身的选择。

**什么会推翻或改写本文的“四柱”叙事？** 我们显式接受三条证伪/改写条件：
- **(a) 发现第五根不可约轴：** 若在真实对齐、物理或复杂系统里发现一类明确的形式化动力学阻障，在 `AbstractDynamics` 级别的极小性检验下既不是 `P1` 投影盲区、也不是 `P2` 维持耗散时间窗、也不是 `P3` 多体交叉粘合阻挫、也不是 `P4` 自指对角展敞，则当前“四柱完备直觉”被当场击破，必须增维或重构；
- **(b) 找到真正的深层折叠：** 若有人构造出比 `dc_MovingCut` 更深且更简的单一非平凡原语，能把现有的某两根柱子真正化约为同一定理的特例（而非字面拼接或人为包壳），则“四柱”退场，“三柱”或更少结构接位；
- **(c) 实际系统接缝失败：** 若按四柱构策面造出的护轨（如 `Open Mirror`、`OPEN_LOCUS`、`AirGapCut`）在真实交互中持续出现系统性失效，则说明它们依赖了某个未曾明示的第五类隐含假设。

---

## 七、机检锚点（`C01`–`C40`）与历史溯源总表

本文所引的全部 40 条核心 Lean 4 声明均绑定于 `leanprover/lean4:v4.30.0-rc2` 的不可篡改 SHA-256 验证收据（零 `sorryAx`），可通过 `python3 -B -O docs/papers/how-four-pillars-emerged-from-change/verify_citations.py --strict` 独立核验。

| 编号 | 阶段 / 支柱 | Lean 声明全名 | 源码位置与行号 | 公理谱 |
|---|---|---|---|---|
| `C01` | A · 零前提关系根 | `Becoming.«四相无自立»` | Grammar.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L324`) | `[]` (`0` ax) |
| `C02` | A · 零前提关系根 | `Becoming.«有常则续不尽»` | Grammar.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L369`) | `[]` (`0` ax) |
| `C03` | A · 零前提关系根 | `Becoming.«根»` | Grammar.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Grammar.lean#L393`) | `[]` (`0` ax) |
| `C04` | A · 零前提关系根 | `Becoming.«像定后当且仅当同行»` | GrammarLaws.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/GrammarLaws.lean#L2755`) | `[]` (`0` ax) |
| `C05` | B · `P1` 观与盲 | `Becoming.Kernel.Modal.merged_reads_alike` | Modal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L207`) | `[]` (`0` ax) |
| `C06` | B · `P1` 观与盲 | `Becoming.Kernel.Modal.agree_refutes_closed_cert` | Modal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L133`) | `[]` (`0` ax) |
| `C07` | B · `P1` 统一母定理 | `Becoming.Kernel.Modal.Closed.cannot_entail` | Modal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L114`) | `[]` (`0` ax) |
| `C08` | B · `独 ⊭` 防火墙 | `Becoming.Kernel.Modal.ParamIndep.cannot_entail` | Modal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L392`) | `[]` (`0` ax) |
| `C09` | B · `验 ⊭` 防火墙 | `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier` | FinitePrefixFirewall.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/FinitePrefixFirewall.lean#L44`) | `[]` (`0` ax) |
| `C10` | B · `独 ⊭` 序不可推 | `Becoming.ReadsNoOrder.not_entails` | PremiseWitnesses.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseWitnesses.lean#L166`) | `[]` (`0` ax) |
| `C11` | B · `P1` 闭环自锁 | `ConstructiveSynthesis.ReflectiveCapture.stateful_turn_locked` | ReflectiveCaptureAndOpenFutureTheory.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureTheory.lean#L136`) | `[]` (`0` ax) |
| `C12` | B · `P1` 闭环自锁 | `ConstructiveSynthesis.ReflectiveCapture.stateful_locked_stays` | ReflectiveCaptureAndOpenFutureTheory.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureTheory.lean#L150`) | `[]` (`0` ax) |
| `C13` | B · `P1` 闭环自锁 | `Becoming.ClosedCapture.unread_course` | ClosedCapture.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean#L192`) | `[]` (`0` ax) |
| `C14` | C · `P2` 存与耗 | `Becoming.Kernel.Modal.gfp_step_viability` | Modal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Modal.lean#L564`) | `[]` (`0` ax) |
| `C15` | C · `P2` 存与耗 | `Becoming.Kernel.DissipativeOpen.neutral_pair_invariant` | DissipativeOpen.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L323`) | `[]` (`0` ax) |
| `C16` | C · `P2` 存与耗 | `Becoming.Kernel.DissipativeOpen.cyclic_pair_dissipative_invariant` | DissipativeOpen.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/DissipativeOpen.lean#L495`) | `[]` (`0` ax) |
| `C17` | C · `P2` 存与耗 | `Becoming.Flow.family_deficit_while_met_ends` | Continuation.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Continuation.lean#L578`) | `[]` (`0` ax) |
| `C18` | C · `P2` 不可逆死线 | `Becoming.Kernel.FiniteCounting.NoReturnAt.recoverable_iff` | FiniteCounting.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean#L296`) | `[]` (`0` ax) |
| `C19` | C · `P2` 双时钟见证 | `Becoming.SeamLoop.recognition_backedge_witness` | SeamLoop.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L838`) | `[]` (`0` ax) |
| `C20` | C · `P2` 算核 DPI 折叠 | `OperationalSpace.DPIAsDissipation.dpi_is_zero_supply_dissipativity` | DPIAsDissipation.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/DPIAsDissipation.lean#L105`) | Std `3` ax |
| `C21` | D · `P3` 合与阻 | `Becoming.Kernel.Enriched.total_refutes_crossed_relations` | Enriched.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean#L385`) | `[]` (`0` ax) |
| `C22` | D · `P3` 合与阻 | `Becoming.Kernel.FiniteCounting.coprime_phase_hit` | FiniteCounting.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/FiniteCounting.lean#L804`) | `[]` (`0` ax) |
| `C23` | D · `P3` 合与阻 | `Becoming.PinwheelTwoThree.no_two_three_collision` | PinwheelTwoThree.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PinwheelTwoThree.lean#L29`) | `[]` (`0` ax) |
| `C24` | E · `P4` 展与开 | `Becoming.Kernel.Diagonal.gap_unsaid` | Diagonal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L44`) | `[]` (`0` ax) |
| `C25` | E · `P4` 展与开 | `Becoming.Kernel.Diagonal.claims_incomplete` | Diagonal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L72`) | `[]` (`0` ax) |
| `C26` | E · `P4` 展与开 | `Becoming.Kernel.Diagonal.Unfolds.never_returns` | Diagonal.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Diagonal.lean#L139`) | `[]` (`0` ax) |
| `C27` | F · `UF1` 逆表示必然 | `UnificationFrontiers.RelationalNecessity.blindness_necessitates_modal_fiber_split` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L178`) | `[]` (`0` ax) |
| `C28` | F · `UF1` 逆表示必然 | `UnificationFrontiers.RelationalNecessity.strict_drain_necessitates_dissipative_deficit` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L299`) | `[]` (`0` ax) |
| `C29` | F · `UF1` 逆表示必然 | `UnificationFrontiers.RelationalNecessity.monotone_window_collapse_necessitates_cutAt` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L346`) | `[]` (`0` ax) |
| `C30` | F · `UF1` 逆表示必然 | `UnificationFrontiers.RelationalNecessity.divergent_prefix_twin_necessitates_monitor_incompleteness` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L370`) | `[]` (`0` ax) |
| `C31` | F · `UF1` 逆表示必然 | `UnificationFrontiers.RelationalNecessity.stance_invariant_dynamics_necessitates_param_indep` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L415`) | `[]` (`0` ax) |
| `C32` | F · `UF1` 极小性见证 | `UnificationFrontiers.RelationalNecessity.modal_pillar_indispensable` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L456`) | `[]` (`0` ax) |
| `C33` | F · `UF1` 极小性见证 | `UnificationFrontiers.RelationalNecessity.dissipative_pillar_indispensable` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L478`) | `[]` (`0` ax) |
| `C34` | F · `UF1` 极小性见证 | `UnificationFrontiers.RelationalNecessity.deadline_pillar_indispensable` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L504`) | `[]` (`0` ax) |
| `C35` | F · `UF1` 极小性见证 | `UnificationFrontiers.RelationalNecessity.prefix_pillar_indispensable` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L527`) | `[]` (`0` ax) |
| `C36` | F · `UF1` 极小性见证 | `UnificationFrontiers.RelationalNecessity.stance_indep_pillar_indispensable` | RelationalNecessity.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L546`) | `[]` (`0` ax) |
| `C37` | G · `UF2` 单一动切投射 | `UnificationFrontiers.DynamicCutCore.dc_movingCut_projects_all_four_pillars` | DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L424`) | `[]` (`0` ax) |
| `C38` | G · `UF2` 跨切口生新 | `UnificationFrontiers.DynamicCutCore.dc_cross_cut_tension_synthesizes_new_feature` | DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L477`) | `[]` (`0` ax) |
| `C39` | G · `UF2` `独 ⊭` 土壤界 | `UnificationFrontiers.DynamicCutCore.dc_soil_not_entails_orientation` | DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L639`) | `[]` (`0` ax) |
| `C40` | G · `UF2` `验 ⊭` 前缀界 | `UnificationFrontiers.DynamicCutCore.dc_finite_cut_log_not_certifies_viability` | DynamicCutCore.lean (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L700`) | `[]` (`0` ax) |

> **修订说明（`C11`–`C12`）：** `ConstructiveSynthesis.ReflectiveCapture.readsShare_memoryless_equiv`（`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFutureTheory.lean#L99`）已证明旧版 `Becoming.RuleCapture.ReadsShare` 会由 `P.refl x` 强迫 `M.Equiv (h x g) (h x g')`，从而退化为无记忆读出；因此 `C11`、`C12` 现已迁至收据 `R_CS` 下真正保留规则状态依赖的 `StatefulReadsShare`（`#L107`，显式要求 `M.le g g' →`）零公理定理 `stateful_turn_locked` 与 `stateful_locked_stays`。同时在当前 `main` 精简主干中，[`Dao.Core.Kernel.Observation.ReadsShare`](../../../formal/Dao/Core/Kernel/Observation.lean#L646-L678) 已同步修正为规则状态单调定义。
