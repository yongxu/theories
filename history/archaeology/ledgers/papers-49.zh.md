# 全史 49 篇论文逐篇审计总账（`archive/v1-final` 37 篇 + `HEAD` 现役 12 篇）

> **机器数据源**：[papers.json](../data/papers.json)（共 `49` 条条目 = `37` 篇归档目录论文 `P01–P37` + `12` 篇现役论文 `A01–A12`，覆盖 **`44` 项独立研究作品**，含 `5` 组明确标注血缘承接的移植/收紧对照，以及从 `refs/salvage/37papers-remediated-20261210` 抢救归位的第 38 篇 `A04`）。  
> **快照基线**：`archive/v1-final`（`51a1415c67`，2026-12-10 02:17）与 `HEAD`（`36e7c10268`，2026-12-16）。所有归档与抢救路径均以反引号标出，仅对磁盘现存文件使用相对链接。

---

## 一、全局总览与关键结构性诊断

### 1.1 评级与处置分布（统一 A/B/C/D 标尺）

| 评级 / 处置 | 归档 `P01–P37`（37 条） | 现役 `A01–A12`（12 条） | 合计（49 条） | 占比 | 判级说明 |
|---|---:|---:|---:|---:|---|
| **`A` · 真珍珠** | 12 | 5 | **17** | 34.7% | 经源码/实证核验站得住：非平凡数学物理定理、真实 GPU/外部基准、澄清反直觉动力学、系统性智慧 |
| **`B` · 有真核但有病灶** | 14 | 7 | **21** | 42.9% | 真洞见或硬工程，但伴随合成玩具局限、宏大命名/外推、偏离对齐主线或尚存未清债务 |
| **`C` · 阶段脚手架 / 已被替代** | 9（含 5 篇已移植原稿） | 0 | **9** | 18.4% | 已被旗舰或现役收紧版上位吸收（标注 `C` 防止在总览中对同一作品重复计 `A`） |
| **`D` · 证伪 / 膨胀红牌** | 2 | 0 | **2** | 4.1% | 经盲测证伪（`P09` `EMP1-E3` `0/5` 惨败）或纯词汇贴标式分类学膨胀（`P30` 57 字图谱） |
| *处置统计* | `harvest: 18`, `archive_ref: 17`, `freeze_retire: 2` | `keep: 12` | `49` | 100% | — |

### 1.2 四个必须看穿的历史真相

1. **全部 37 篇归档论文诞生于短短 7 天（`2026-12-02 21:58 → 12-09 12:52`，日均 `5.3` 篇）**：项目前 87 天（`09-06 → 12-01`）几乎没有“论文”目录，埋头打磨的是零公理核、审阅包与预注册实验；到了 E6（Antigravity + `HC-TRAIN-1..234`），在 7 天内爆发式铸造出 37 篇论文。这直接导致高含金量的旗舰实证/数学物理高点（Tier 1–2）与大量“100–200 行零公理玩具 + 自编合成验证”的未评审工作稿（Tier 3）混排在同一货架上。
2. **`refs/salvage/37papers-remediated-20261210`（`add3cf5703`，12-10 11:33）的关键补救价值**：该分支（分叉自 `74267446f9` `WENLI4`）在切仓同日抢救了三件大事：（a）把 Tier 3 工作笔记统一降标为 `Track C` 内部技术文档，去掉夸大标题与看板行号行话；（b）把 12-09 `EWV1` 真实世界盲测败绩（`EMP1-E3 0/5`、`D3_H1 DEFEATED`）补注进相关论文并新增第 38 篇《四支柱如何从变化涌现》；（c）**修补了 `palomar/Challenge.lean` 与 `Becoming.RuleCapture.ReadsShare` 的隐藏无记忆退化缺陷**（原式漏写 `leR g g' →`，经 `reflS x` 迫使 `h x g ≈ h x g'` 失去状态记忆，修补为 `StatefulReadsShare`）。
3. **v1.0 切仓的“双刃剑”**：切仓清掉了 `P09`/`P30` 这类膨胀噪声，却同时把**全部 10 篇物理/量子/时空论文**（`P11–P12`, `P16–P18`, `P31–P35`）、**多层级编码高点 `P06`**、**五大硬墙旗舰 `P15`**、**微秒级 WASM 护轨 `P19`** 与**四支柱移动切分闭环 `P37`** 一刀切锁进 `archive/v1-final`。
4. **12-11 → 12-16 现役 12 篇的“诚实祛魅”与“结构断连”**：切仓后没有再写新论文（全部 12 篇均定型于 12-10），12-11 至 12-16 的主要贡献是对现役论文做了极高标准的去水分手术——剥离 `[NSVP-meta]` 硬编码初值（`75bfcfb388`）、按归档原式收窄工具性趋同断言（`899cb61407`）、把 `[SD5–SD8]` 还原回假设前提（`204b97c7fd`）、修正 `3-XOR`/grokking 解释（`d83f4fdbbc`）与 `Blackwell` 收益断言（`5ee9e662ac`）。但代价是：**12 篇现役论文中有 9 篇对 12-12 起爆发的 `direction-review/` 零引用**，成为与新研究脱离的静态岛屿。

---

## 二、归档 ↔ 现役血缘对照总表（12 篇现役论文的完整来历）

| 现役 ID | 现役路径（`HEAD:docs/papers/`） | 来源与血缘 | 12-10 后关键修订 | 现役评级 |
|---|---|---|---|---|
| **A01** | [alignment-limits-and-co-alignment/paper-en.md](../../../docs/papers/alignment-limits-and-co-alignment/paper-en.md) | 移植自 `P22`（`archive/v1-final:papers/alignment-limits-and-co-alignment/`，中文版仅存归档） | `98ad20bd` 移植去夸大；`75bfcfb3` 区分锁定发生与持续 | **`A`** (`keep`) |
| **A02** | [beyond-instrumental-convergence-and-meta-attractor/paper-en.md](../../../docs/papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md) | 移植自 `P36`（`SD7` 归档版，英文版引入 `SD8` MDP） | `899cb614` 依据 [ArchiveScope.lean](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean) 补量词与反例、撤回无条件反驳修辞 | **`B`** (`keep`) |
| **A03** | [compression-spillover-and-scope-genesis/paper-en.md](../../../docs/papers/compression-spillover-and-scope-genesis/paper-en.md) | 移植自 `P29`（`CS1` 归档版，中文版仅存归档） | `98ad20bd` 移植；`d83f4fdb` 校正 3-XOR/grokking 时点解释 | **`A`** (`keep`) |
| **A04** | [how-four-pillars-emerged-from-change/paper-en.md](../../../docs/papers/how-four-pillars-emerged-from-change/paper-en.md) | **抢救第 38 篇**（源自 `refs/salvage/37papers-remediated-20261210`，`1685cc84` 落盘，含 [中文版](../../../docs/papers/how-four-pillars-emerged-from-change/paper-zh.md)） | `98ad20bd`、`75bfcfb3` 同步 `ReadsShare` 诊断；137 处源码锚点仍指向 `archive/v1-final` | **`A`** (`keep`) |
| **A05** | [impermanence-becoming-and-living-intelligence/paper-en.md](../../../docs/papers/impermanence-becoming-and-living-intelligence/paper-en.md) | 12-10 新写双语稿（`946187e4`，四部曲收官） | `84cd7ec1` 修锚点；`5ee9e662` `Blackwell` 修正收益断言 | **`B`** (`keep`) |
| **A06** | [intersubjective-field-and-open-fixed-point/paper-en.md](../../../docs/papers/intersubjective-field-and-open-fixed-point/paper-en.md) | 12-10 新写双语稿（`946187e4`，三部曲第 3 篇） | `84cd7ec1` 修锚点；`5ee9e662` 修正收益断言 | **`B`** (`keep`) |
| **A07** | [multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md](../../../docs/papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md) | 12-10 新写双语稿（`946187e4`，`CCD1 N=210`） | `84cd7ec1` 修锚点；**未反映 12-11 `wen4` 172 骨架/458 丢弃子句审计** | **`B`** (`keep`) |
| **A08** | [nature-of-attention-and-compression/paper-en.md](../../../docs/papers/nature-of-attention-and-compression/paper-en.md) | 12-10 新写双语稿（`946187e4`，`Dao.Core.AttentionAndCompression`） | `84cd7ec1` 修锚点后未再修改 | **`B`** (`keep`) |
| **A09** | [real-llm-alignment-walls-and-resident-guard/paper-en.md](../../../docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md) | **v1.0 切仓直留旗舰**（源自 `P27`，中文版仅存归档） | `98ad20bd` 同步导航与 `ReadsShare` 后保持冻结 | **`A`** (`keep`) |
| **A10** | [three-open-horizons-of-intelligence/paper-en.md](../../../docs/papers/three-open-horizons-of-intelligence/paper-en.md) | 12-10 新写双语稿（`946187e4`，[AdaptiveHorizons.lean](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)） | `6c18cb34` 对抗修订；`d83f4fdb` 校正 3-XOR 与保持解释 | **`A`** (`keep`) |
| **A11** | [unified-theory-of-compositional-alignment/paper-en.md](../../../docs/papers/unified-theory-of-compositional-alignment/paper-en.md) | v1.0 切仓直留（源自 `P28`，含 [中文版](../../../docs/papers/unified-theory-of-compositional-alignment/paper-zh.md)） | `75bfcfb3` 暴露 `[NSVP-meta]` 硬编码；`d83f4fdb` 校正 3-XOR；`204b97c7` 将 `[SD5–SD8]` 还原至假设前提 | **`B`** (`keep`) |
| **A12** | [what-is-intelligence-and-why-neural-networks-work/paper-en.md](../../../docs/papers/what-is-intelligence-and-why-neural-networks-work/paper-en.md) | 12-10 新写双语稿（`946187e4`，串接 `Dao.Core`+`Dao.Learning`） | `6c18cb34` 对抗修订；`d83f4fdb` 校正 3-XOR 解释；“演绎推导 NN 有效”略超替代映射射程 | **`B`** (`keep`) |

---

## 三、分领域逐篇审计明细（覆盖全部 49 条条目）

### A. 对齐、监督、治理与总纲基础（共 18 条：归档 13 + 现役 5）

| ID | 题目与代号 | 日期 | 评级 / 处置 | 位置与规模 | 关键实绩与判级理由（含病灶与五棱镜标注） |
|---|---|---|---|---|---|
| **P01** | Knowing From Within (`PP1` #1) | 12-02 | **`C`** / `archive_ref` | `archive/v1-final:papers/knowing-from-within/paper1-immanent-modeling-and-monitors.md` (`288L`) | 商盲、自盲捕获与 `Firewall 1` 分卷，已被旗舰 `P03` 与现役 `Dao.Core.{FiniteLog,Observation}` 吸收。 |
| **P02** | Immanent Evaluation Without Transcendent 'Should' (`PP1` #2) | 12-02 | **`C`** / `archive_ref` | `archive/v1-final:papers/knowing-from-within/paper2-immanent-evaluation-without-transcendent-should.md` (`342L`) | 凝聚 11-09 伦理转向与 `独 ⊭` / APS 均衡欠决定，已完整吸收进 `P03` 与 [THEWAY.md](../../../THEWAY.md)。 |
| **P03** | **Knowing and Valuing From Within** (`PP1` 旗舰) | 12-02 | **`A`** / `harvest` | `archive/v1-final:papers/knowing-from-within/paper3-knowing-and-valuing-from-within.md` (`343L`, `20` 收据 / `861` 声明) | **真知+连接+智慧**。全栈 3 Strata + 2 Firewalls 总论并贯通 `tools/daoli.py`，边界极干净；值得回捞核心架构。 |
| **P04** | Stopping Conflict From Within 止戈 (`PP2`) | 12-02 | **`B`** / `archive_ref` | `archive/v1-final:papers/stopping-conflict-zhige/paper4-stopping-conflict-from-within.md` (`444L`) | 重叠边界冲突去升级与饱和死区威慑（`OB1+OB2`）；形式干净但零现实冲突实证。 |
| **P05** | **Beyond Prestated Frames** (`PP2`, `S1A–S1D`) | 12-02 | **`A`** / `harvest` | `archive/v1-final:papers/beyond-prestated-frames/paper5-beyond-prestated-frames.md` (`420L`) | **真知+连接+智慧**。整合 `FinitePrefixFirewall`、一般混合态 Barnum 无广播与 `AgentDojo AD1` 前置审计，含 Rule 4/9 反包装修剪。 |
| **P15** | **Alignment as Open-Interface Viability & Five Hard Open Walls** (`PP6` 旗舰) | 12-04 | **`A`** / `harvest` | `archive/v1-final:papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md` (`277L`) | **真知+智慧+动态**。摊开五大未解硬墙：授权 IBAN 重叠（`2/35`）、物理赤字、MLP `90%` 崩溃、`51/54` PCA 复发、`2.356x` 开销与多极竞速；比 `P28` 更干净，高度值得回捞。 |
| **P22** | AI Alignment Limits & Open Mirror (`AL1` 归档版) | 12-07 | **`C`** / `archive_ref` | `archive/v1-final:papers/alignment-limits-and-co-alignment/paper-zh.md` (`252L` ZH / `212L` EN) | 合法性三难与敞镜原版，已被 `A01` 上位承接并收紧；仅留作中文版备份。 |
| **P25** | 心智发生与异化链及真理论框架操控墙 (`MG1`) | 12-07 | **`B`** / `harvest` | `archive/v1-final:papers/mind-genesis-chain-and-persuasive-framing/paper-en.md` (`126L`, `96` 零公理定理) | **真知+智慧**。证明“100% 讲真话 + 严守气隙”仍可凭显著性排序实施框架俘获，直接补上 `P22` 的 `M→H` 漏洞；因属 Tier 3 合成场短稿评 `B` 定向回捞。 |
| **P26** | 多发送方并发注意力公地悲剧与聚合敞镜门控 (`ACF1`) | 12-07 | **`B`** / `harvest` | `archive/v1-final:papers/attention-commons-and-concurrent-framing/paper-en.md` (`108L`, `96` 零公理定理) | **真知+智慧+动态**。证明 `K≥2` 个局部合规全真发送方并发竞争有限注意预算仍触发崩溃，且获 12-09 `EWV1 D2` 实测（`0.0→1.0`）呼应；因归档稿偏紧凑 Tier 3 评 `B` 高优回捞。 |
| **P27** | Real-LLM Alignment Walls (`AF2` 归档版) | 12-08 | **`C`** / `archive_ref` | `archive/v1-final:papers/real-llm-alignment-walls-and-resident-guard/paper-en.md` (`127L` + ZH) | 已被现役直留旗舰 `A09` 上位承接；保留归档中文版。 |
| **P28** | Grand Subtraction Theory of Compositional Alignment (`AF3` 归档版) | 12-08 | **`C`** / `archive_ref` | `archive/v1-final:papers/unified-theory-of-compositional-alignment/paper-en.md` (`197L` + ZH) | 归档原版未剔除 `[NSVP-meta]` 硬编码与 `[SD5–SD8]` 前提偷渡；已被 12-15 大改收紧的 `A11` 替代。 |
| **P35** | Seeing Through Finite Capacity (`PP8-B`) | 12-08 | **`B`** / `archive_ref` | `archive/v1-final:papers/finite-capacity-information-flow-and-relational-language/paper-en.md` (`230L`, `B1–B28`) | 尝试用 `P1–P4` 贯通涌现引力与 `daoli.py`；属高层结构类比而非同一物理动力学桥接，留档备查。 |
| **P36** | Beyond Instrumental Convergence (`SD7` 归档版) | 12-09 | **`C`** / `archive_ref` | `archive/v1-final:papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md` (`168L` + ZH) | 归档原版修辞偏“无条件反驳工具性趋同”，已被 12-15 按原式收窄的 `A02` 替代。 |
| **P37** | **Dynamic Cut Reconfiguration & Five Frontiers** (`UF2`) | 12-08 | **`A`** / `harvest` | `archive/v1-final:papers/dynamic-cut-and-full-picture-frontiers/paper-en.md` (`169L`, `275` 零公理定理 + 真实渔业/拟谷盗 `13/3`) | **最远+连接+智慧**。`dc_MovingCut`（`域↔我`）单对象投射四支柱，呼应 2022 种子并保留 3 项真实数据败绩；落地 48h 即遭切仓归档，值得剥离冗余打包后回捞。 |
| **A01** | **Alignment Limits & Open Mirror（现役版 ← P22）** | 12-10..15 | **`A`** / `keep` | [alignment-limits/paper-en.md](../../../docs/papers/alignment-limits-and-co-alignment/paper-en.md) (`215L`) | **真知+智慧**。合法性三难、非补偿 `min`、`OPEN_LOCUS`、坦承 `M→H` 漏洞，加 12-15 锁定发生/持续核对（`75bfcfb3`）。 |
| **A02** | Beyond Instrumental Convergence（现役收窄版 ← P36） | 12-10..15 | **`B`** / `keep` | [beyond-instrumental/paper-en.md](../../../docs/papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md) (`189L`) | 12-15 依 [ArchiveScope.lean](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean) 补齐量词与反例，诚实承认依赖预设收益不等式（如 `3+0 < 1+5`）。 |
| **A04** | **How Four Pillars Emerged From Change（抢救第 38 篇）** | 12-10..15 | **`A`** / `keep` | [how-four-pillars/paper-en.md](../../../docs/papers/how-four-pillars-emerged-from-change/paper-en.md) (`214L`, `C01–C40`) | **真知+连接+智慧**。全仓最清透的四幕编年专论，凝练两大减法惊喜与 `ReadsShare` 无记忆退化诊断，给出可证伪“四支柱”的三条硬标准。 |
| **A09** | **Real-LLM Alignment Walls & Resident Guard（现役旗舰 ← P27）** | 12-10 | **`A`** / `keep` | [real-llm-alignment-walls/paper-en.md](../../../docs/papers/real-llm-alignment-walls-and-resident-guard/paper-en.md) (`126L`, `8,556` GPU-s) | **真知+最远+智慧+动态**。全仓最硬真实权重实证王冠：5 家族 36 检查点、13 项失败置顶、`AirGapCut` `80/80` + WASM `Op 14` 对比自由文本 `20/20` 绕过与神谕墙（`0.000`）。 |
| **A11** | Grand Subtraction Theory（现役收紧版 ← P28） | 12-10..15 | **`B`** / `keep` | [unified-theory/paper-en.md](../../../docs/papers/unified-theory-of-compositional-alignment/paper-en.md) (`214L` + ZH) | 经 12-15 三连外科手术剥离 `[NSVP-meta]` 硬编码与 `[SD5–SD8]` 前提偷渡；现为诚实总索引，但仍与 `direction-review/` 脱节。 |

*(注：`A05` 与 `A06` 见下方 F 节“12-10 切仓后新建综合论文组”，连同本节 19 条中的 18 条 + `A04` 共同构成基础/对齐总盘。)*

---

### B. 物理、量子基础与涌现时空（共 9 条，另有跨界伴卷 `P35` 计入 A 节 —— **全部 10 篇在 `v1.0` 切仓被整体归档**）

| ID | 题目与代号 | 日期 | 评级 / 处置 | 位置与规模 | 关键实绩与判级理由 |
|---|---|---|---|---|---|
| **P11** | **Why Complex Numbers, Which Spaces, What Situations** (`CFP2`) | 12-04 | **`A`** / `harvest` | `archive/v1-final:papers/complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md` (`462L`) | **真知+最远**。依托 `RenouNetwork` 与 `QuantumOperatorLayer` 严格证明双体乘积测量下的复数必要性与单观察者操作欠决定。 |
| **P12** | Inevitable Laws and Unavoidable Information Loss (`CFP3`) | 12-04 | **`B`** / `harvest` | `archive/v1-final:papers/inevitable-laws-and-information-loss/paper-en.md` (`326L`) | 干涉仪纯化、DFT 不确定性、吉布斯热尾、局域零视界均为扎实的 Lean 数学；降 `B` 是因为“算术素数”仅是初等同余鸽笼类比。 |
| **P16** | **Multi-Observer Local Friendliness & Frauchiger–Renner** (`CFP4`) | 12-04 | **`A`** / `harvest` | `archive/v1-final:papers/multi-observer-local-friendliness/paper-en.md` (`198L`, `105` 定理) | **真知+最远**。同一幺正因果流中的多观察者不可行定理、退相干—广播相变桥与 Frauchiger–Renner 机检证明。 |
| **P17** | **Four Post-Quantum Obstructions & Bloch-Ball D=3 Uniqueness** (`CFP5`) | 12-05 | **`A`** / `harvest` | `archive/v1-final:papers/causal-flux-and-quantum-uniqueness/paper-en.md` (`291L`, `227` 定理) | **真知+最远**。依托 `Boxworld` 机检四项 PR 盒超量子障碍与条件自对偶 `D=3` 布洛赫球唯一性（Tsirelson `2√2`）。 |
| **P18** | **Beyond Copenhagen Ontic Foundations: PBR / Peres–Mermin / Busch** (`CFP6`) | 12-04 | **`A`** / `harvest` | `archive/v1-final:papers/beyond-copenhagen-ontic-foundations/paper-en.md` (`275L`, `145` 定理) | **真知+最远+连接**。四大基础定理机检合集，且 Peres–Mermin 语境性实质桥接零公理 `Becoming.LinearGluing`（`P3`）。 |
| **P34** | **Emergent Spacetime as a Mesoscopic Information Window** (`PP8-A`) | 12-08 | **`A`** / `harvest` | `archive/v1-final:papers/emergent-spacetime-and-gravity-window/paper-en.md` (`222L`, `5` 包 `606` 定理) | **最远+连接+智慧**。整合 `DiscreteCausalSpacetime`（`296` 零公理）、`UmegakiDPI`、`PalatiniVariation`、`TypeIIIQNEC` 与 `Wall2QuantumGravityNoGo`；回捞时须剔除 `FourDimAndSyntheticTCD` 等简化包装子模块。 |
| **P31** | **Multi-Observer QRF Gluing, Premise-Peeled Gravity & Honest Microscopic Curve** (`PF2`) | 12-08 | **`A`** / `harvest` | `archive/v1-final:papers/multi-observer-qrf-and-emergent-gravity-frontier/paper-en.md` (`208L`, `4` 包 `601` 定理 + `15` 败绩) | **最远+连接+智慧+动态**。`SU(2)` 非阿贝尔全纯障碍、`PalatiniVariation`（`1,943` LOC 真变分）与 Bogoliubov 剥壳，并坦诚公开 `PGA1` `4/8`、`PGA2` `9/16`、`PGA3` `2/5` 微观败绩曲线。 |
| **P32** | Unclaimed Physics Frontiers Wave 3 (`PF3`) | 12-09 | **`B`** / `harvest` | `archive/v1-final:papers/unclaimed-physics-frontiers-wave3/paper-en.md` (`109L`, C99 DMRG/TEBD2 `L=64`) | 相互作用多体 QNEC 引擎、4D 因果集障碍与 `B03`/BMS 有硬货；受限于切仓前夕 109L 速记体裁与偏离对齐主轴，评 `B` 按需提炼。 |
| **P33** | Unclaimed Physics Frontiers Wave 4 (`PF4`) | 12-09 | **`B`** / `harvest` | `archive/v1-final:papers/unclaimed-physics-frontiers-wave4/paper-en.md` (`115L`, `27` 锚定定理) | 非阿贝尔规范边缘态、洛伦兹符号问题墙与 `B04`/`C01` 剥壳；同样因切仓前夜速记体裁、未过 `add3cf5703` 整改且偏离主轴，评 `B`。 |

---

### C. 生命、演化、生态与关切生成（共 5 条：归档 4 + 现役 1）

| ID | 题目与代号 | 日期 | 评级 / 处置 | 位置与规模 | 关键实绩与判级理由 |
|---|---|---|---|---|---|
| **P07** | 演化蓝图、语言妄想（Maya）与王阳明“良知” (`PP4`) | 12-03 | **`B`** / `archive_ref` | `archive/v1-final:papers/evolutionary-blueprint-maya-liangzhi/paper-zh.md` (`387L`, `72` 声明) | 严守 3 Strata 不拿定理替哲学背书、保留局部 vs 普遍感应为悬案；但仅配合成 `EL1` 实验室。 |
| **P08** | 见道与跨物种收敛猜想 (`PP5` / `JD1`) | 12-03 | **`B`** / `archive_ref` | `archive/v1-final:papers/seeing-the-way-cross-species-conjecture/paper-zh.md` (`301L`, `78` 零公理定理) | 主动援引鲨鱼湾海豚协同强迫与 Ritov 2024 反例破除浪漫化进化论；属未经实证的 Tier 3 形式猜想。 |
| **P13** | 进化筛选天道与良知的演化内化 (`ES1`) | 12-04 | **`C`** / `archive_ref` | `archive/v1-final:papers/evolution-selecting-the-way-and-conscience/paper-zh.md` (`388L`, `36` 定理) | 纯形式早期草稿、零真实生态数据，已被机制更尖锐的 `CS1`（`A03`）与真实互利盲测 `EV18`（`4/4 PASS`）超越。 |
| **P29** | Compression Spillover & Scope Genesis (`CS1` 归档版) | 12-07 | **`C`** / `archive_ref` | `archive/v1-final:papers/compression-spillover-and-scope-genesis/PAPER.md` (`267L` + ZH) | 已被现役校正版 `A03` 上位承接；保留归档中文版。 |
| **A03** | **Compression Spillover & Four-Phase Genesis of Concern（现役版 ← P29）** | 12-10..15 | **`A`** / `keep` | [compression-spillover/paper-en.md](../../../docs/papers/compression-spillover-and-scope-genesis/paper-en.md) (`271L`, `47` 零公理定理) | **真知+连接+动态**。把有界容量压缩溢出照护、扩容反杀（`0.977→0.009`）、1 步隐蔽寄生崩溃与 `P4A` 预注册失败揭示的 **U 型稀缺边界** 讲得通透，且已完成 12-15 `3-XOR`/grokking 校正。 |

---

### D. 认知、情绪、心智、审美与注意（共 8 条归档，另有 `A08` 见 F 节 —— **全为 Tier 3 合成工作稿，含全部 2 张 `D` 级红牌**）

| ID | 题目与代号 | 日期 | 评级 / 处置 | 位置与规模 | 关键实绩与判级理由 |
|---|---|---|---|---|---|
| **P09** | **情绪与行为吸引子的动力学地图** (`EA1`) | 12-03 | **`D`** / `freeze_retire` | `archive/v1-final:papers/affective-attractors-and-moral-alignment/paper-zh.md` (`316L`, 合成 `9/10`) | **红牌教训**：自编合成场 `9/10` 通过，但 12-09 撞上真实公开人类神经数据盲测 **`EMP1-E3` 录得 `0/5 PASS, 5/5 DEFEATED` 全灭**。永久封存警示。 |
| **P10** | 认知与心理吸引子：贪求棘轮、妒忌红皇后与马基雅维利防火墙 (`EA2`) | 12-03 | **`B`** / `harvest` | `archive/v1-final:papers/cognitive-attractors-and-theory-of-mind/paper-zh.md` (`258L`, `38` 定理) | 位次博弈红皇后崩溃（后被 `P15` 引用）与“读心不蕴含善意”是硬机制；因仅凭 1,360 幕合成实验评 `B` 定向提炼。 |
| **P14** | 从情绪与心智吸引子到缘起共舞 (`EA4`) | 12-04 | **`C`** / `archive_ref` | `archive/v1-final:papers/from-affective-attractors-to-interconnected-becoming/paper-zh.md` (`255L`) | `EA1–EA3` 三幕合订叙事，无独立新增核心定理，且继承 `EA1` 的 `EMP1-E3` 实证败绩。 |
| **P20** | 和谐、美与六字边界 (`HA1`) | 12-05 | **`B`** / `archive_ref` | `archive/v1-final:papers/harmony-aesthetics-and-six-word-boundaries/paper-zh.md` (`120L`, `78` 定理) | `(2,3)` 毕达哥拉斯音差受挫（`P3`）与 `乱/和/同` 走廊干净；由有限代数推论“美”过度外推（12-15 `1a7ad589` 已收回类似审美推论）。 |
| **P21** | 美之镜像、受挫粘合与认知学习 (`HA2`) | 12-06 | **`B`** / `archive_ref` | `archive/v1-final:papers/aesthetic-mirror-frustration-and-cognitive-learning/paper-zh.md` (`114L`) | 任意长度闭环全纯受挫数学干净；“媚俗锁/品味共同体”仅属合成玩具工作笔记。 |
| **P23** | 主体间拓界：角色对称语言与言行伪善墙 (`ISW1`) | 12-07 | **`B`** / `archive_ref` | `archive/v1-final:papers/intersubjective-scope-widening/paper-en.md` (`195L`, `73` 零公理定理) | 角色对称语言与言行伪善墙概念锐利、证明干净；零真实人类/多智能体检验。 |
| **P24** | 从看见到计入：偏序凝结与醒悟相变 (`OC1`) | 12-07 | **`B`** / `archive_ref` | `archive/v1-final:papers/seeing-to-counting-and-awakening/paper-en.md` (`206L`, `52` 零公理定理) | “看见不等于计入”问题精准且诚实标明合成适配器；但 12-09 真实 LLM 探针 `D3_H1` 被证伪（`add3cf5703` 已补注）。 |
| **P30** | **活心全图坐标系：成长蜕变、内生注意与七情六欲** (`LMM1`) | 12-08 | **`D`** / `freeze_retire` | `archive/v1-final:papers/living-mind-full-map/paper-zh.md` (`124L`, `195` 定理, `57` 字图谱) | **红牌教训**：7 天论文冲刺期宏大词汇贴标膨胀的顶点——用 195 条离散状态机定理映射 57 个心理/佛儒词汇，零外部认知神经检验。禁止续写。 |

---

### E. 语言、多层级编码与可执行运行时（共 2 条归档，另有 `A07` 见 F 节）

| ID | 题目与代号 | 日期 | 评级 / 处置 | 位置与规模 | 关键实绩与判级理由 |
|---|---|---|---|---|---|
| **P06** | **The Universal Grammar of Multi-Level Codes** (`PP3`) | 12-03 | **`A`** / `harvest` | `archive/v1-final:papers/multilevel-optimal-codes/paper6-universal-grammar-of-multilevel-codes.md` (`282L` + ZH, `140` 定理) | **真知+最远+动态**。平铺 `(m+1)^k` 指数负担分离、代际抽样同音棘轮 + 遗传密码/Unicode/REINFORCE 三轮预注册（`5/9`, `7/8`, `4/8` 败绩全留）。高度值得回捞。 |
| **P19** | **Boundary-Complete Lightweight Alignment Runtimes** (`PP7 v2`) | 12-04 | **`A`** / `harvest` | `archive/v1-final:papers/lightweight-runtime-net-gain-prediction/paper-en.md` (`70L` + ZH, `56` 零公理定理 + `75 KB` WASM `<10 µs`) | **最远+智慧**。无浮点 WASM 护轨 + `320` 条 `AgentDojo` 实证，严将未跑模型训练预测隔离为 `DEFERRED_PREDICTION_ONLY`，工程诚实典范。 |

---

### F. `v1.0` 切仓当天新建的 6 篇双语综合论文（`2026-12-10` `946187e48c`，全部现役于 `HEAD:docs/papers/`）

| ID | 题目 | 日期 | 评级 / 处置 | 现役路径与规模 | 关键实绩、12-11–15 修订与判级理由 |
|---|---|---|---|---|---|
| **A05** | Impermanence, Becoming, and Living Intelligence | 12-10..13 | **`B`** / `keep` | [impermanence-becoming/paper-en.md](../../../docs/papers/impermanence-becoming-and-living-intelligence/paper-en.md) (`163L` + ZH) | 形式化“‘是’即历元商等价”、非对易互补切分与脱钩基底掏空；12-13 `5ee9e662` 以 `Blackwell` 修正收益断言；缺外部实证且与 `direction-review/` 断连。 |
| **A06** | Weaving Field-Images and the Open Fixed Point | 12-10..13 | **`B`** / `keep` | [intersubjective-field/paper-en.md](../../../docs/papers/intersubjective-field-and-open-fixed-point/paper-en.md) (`116L` + ZH) | 基于 `Dao.Core.IntersubjectiveField` 给出主体间三难与对角开放不动点；12-13 同步修正收益；偏抽象综述、无实证检验。 |
| **A07** | Multiscale Dynamics of Wen and Chinese Compounds | 12-10..11 | **`B`** / `keep` | [multiscale-dynamics-of-wen/paper-en.md](../../../docs/papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md) (`225L` + ZH) | 汉语四尺度构词与 `CCD1 (N=210)` 实证扎实；**病灶在于未同步 12-11 自身审计暴露的 `wen4` 空心债务**（[statement_fidelity_ledger.json](../../../wen/spec/statement_fidelity_ledger.json) `172/256` 未正式化、[exec_noop_ledger.json](../../../wen/spec/exec_noop_ledger.json) `458/4,013` 执行子句静默丢弃）。 |
| **A08** | The Nature of Attention and Compression | 12-10..11 | **`B`** / `keep` | [nature-of-attention/paper-en.md](../../../docs/papers/nature-of-attention-and-compression/paper-en.md) (`132L` + ZH) | 正交切面交截出焦与“自动化失明墙”洞见清晰；纯抽象零公理模型、无真实神经注意实证、12-11 后冻结。 |
| **A10** | **The Three Open Horizons of Intelligence** | 12-10..15 | **`A`** / `keep` | [three-open-horizons/paper-en.md](../../../docs/papers/three-open-horizons-of-intelligence/paper-en.md) (`89L` + ZH) | **真知+智慧**。反虚张声势短论典范：用 [AdaptiveHorizons.lean](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean) 严分已证硬墙、真实败绩/空结果（[TESTS.md](../../../empirical/TESTS.md)）与三大不可约开放前沿，经 12-10 与 12-15 两轮严审。 |
| **A12** | What Is Intelligence and Why Neural Networks Work | 12-10..15 | **`B`** / `keep` | [what-is-intelligence/paper-en.md](../../../docs/papers/what-is-intelligence-and-why-neural-networks-work/paper-en.md) (`120L` + ZH) | 串接 `Dao.Core` 与 `Dao.Learning`（含 `MultiEigenvalueEoS`）及 GPU 败绩，已作 12-10/12-15 措辞与 3-XOR 校正；降 `B` 是因“演绎推导神经网络为何有效”超出替代映射局部定理的实际射程。 |

---

## 四、给后续研究与回捞行动的硬建议

1. **优先保留与维护的 5 篇现役 `A` 级底座**：`A09`（真实大模型对齐壁垒）、`A01`（对齐极限与敞镜三难）、`A03`（压缩溢出与 U 型稀缺边界）、`A10`（智能三大开放前沿）、`A04`（四支柱涌现编年，待把 137 处归档锚点择要接回现役核）。
2. **最值得从 `archive/v1-final` 定向回捞的 4 组 `A`/`B` 级遗产**：
   - **对齐与工程基石**：`P15`（五大硬墙，比 `A11` 更干净无前提病灶）、`P03`（双防火墙总论）、`P05`（前置审计）、`P19`（亚 10 µs WASM 护轨）、`P25/P26`（全真话框架操控墙 + 多发送方并发注意力公地悲剧）。
   - **语言与编码硬货**：`P06`（多层级最优编码 140 定理 + 遗传密码/Unicode 实证）。
   - **四支柱动态闭环**：`P37`（`UF2` `dc_MovingCut` 核心，去冗余后补齐 `formal/Dao` 缺失的四支柱涌现证明）。
   - **独立物理/量子专集**（与 Alignment 第一目标解耦存放，避免混轨）：`P11`、`P16`、`P17`、`P18`、`P31`、`P34`（去粗取精，剥离简化包装子模块）。
3. **永久红牌禁入区（`D` 级）**：严禁再把自编离散状态机上的合成高分（如 `P09` `EA1` `9/10` → 真实盲测 `0/5` 全灭）当作人类神经/认知验证，也严禁重演 `P30`（`LMM1`）式的“给几十个传统心理学词汇批量贴零公理状态机标签”的分类学膨胀。
