# 汉字多态与多义的形式律、经验提取与全图落位（`CP1`）

[首页](../../../README.md) · [English](CHARACTER-POLYMORPHISM.md) · [形式核](../KERNEL.zh.md) · [智慧极小核](../daoli/WISDOM-KERNEL.zh.md) · [道理罗塞塔](../daoli/DAOLI-ROSETTA.zh.md) · [边界演算](BOUNDARY-CALCULUS-AND-WORDS.zh.md) · [生生之道](../../../THEWAY.md)

*2026 年 12 月 5 日（`CP1` 里程碑 3 — 全图落位文档与跨会话综合）。*

> **核心发现：** 汉字“一字多义”并非只需靠庞大的一义一字词典消除的表面歧义。在表层多义复用之下，存在两类数学结构截然不同的机制：其一是**结构化的“算子 $\perp$ 载体域”多态（Polymorphism）**（`通、理、生、打、开、合、道`），即单个字形在不同领域之间携带同一个不变量算子，而由语境提供载体域坐标；其二是**偶然同形 / 简繁合并同音异源（Accidental Homonymy）**（`花、白、干、别`），即互无算子同构关系的多个义项偶然共用同一表层符号。只要共用同一表层字的各义项占据互不相交的语境纤维（`FiberContextDisjoint`），语境辅助解码即可达到零残余速率（$H(M \mid S, C) = 0$），且多态因子分解带来严格的 $O(k) \to O(1)$ 描述长度压缩——令自然语言词表严格落于破坏性单字塌缩与不可承受的一义一字爆炸之间的**帕累托甜蜜点（`1 < 2 < 4`）**。

> **验证与证据分级（Rule 1 & Rule 2）：**
> - **Stratum 1（Lean 4 形式模块）：** 已完成实时构建与核校验：[`CharacterPolymorphism.Core`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/Core.lean)（`32` 条定理常量、`0` authored 公理 `[]`，仅依赖 `Init` + `Becoming.*` + `GenerativeViability.Core`，零 Mathlib）、[`CharacterPolymorphism.InformationBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/InformationBounds.lean)（`28` 条定理常量，Mathlib + `ProbabilityCore.RelativeEntropyDPI`，仅标准三公理 `[Classical.choice, Quot.sound, propext]`）与根模块 [`CharacterPolymorphism.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean)（`7` 条 authored 定理，含 `character_polymorphism_master_synthesis`）。`lake +leanprover/lean4:v4.30.0-rc2 build CharacterPolymorphism`（`3457` 项任务、`0` 错误、`0` 警告、`0` `sorry`）、`-O` 安全校验脚本 [`check_character_polymorphism.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py) `--with-tampers`（`12/12` 篡改测试通过，`67` 条 authored 定理 / `166` 条 authored 声明）与 `--check-only` 均已**通过**，并签发 [`character-polymorphism-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json)（`status: "passed"`、`tampers_checked: true`；满足 Gate 2 / 3a / 3b / 4）。
> - **Stratum 2（本地语料实证流水线）：** 已在纯 Python `3.11.2` 标准库（`-B -O`，`seed=20261205`，零网络，`12/12` 单元测试通过，`--check` 退出码 `0`）下离线跑通，覆盖本地 `685` 份文献、`4,037,074` 个汉字（5 大领域），包含 `265` 条目标例句 + `24` 条 `如` 探针例句 + `10` 条失效边界原文（全部 100% 机检逐字匹配本地语料）。
> - **跨会话合流：** 严格不触碰全局热点文件与冻结核目录，准备在 Wave A（`LU1`）与 Wave C（`SK1`）落主线后与 `NDB1` 一同于 **Wave D** 收拢。

---

## 1. 核心发现与问题：为何汉字多态关乎“见道”？

“见道”研究的是身处同一因果流中的有限心智如何识别不变量、避免盲区并实现无守门人协作。任何有限语言系统——无论是自然汉语、文言简铭，还是人工智能的内部表征空间——都面临无法回避的压缩两难：

1. **过粗塌缩（单字混并 / 分辨不足）：** 将在同一语境中共同出现的不同义项合并到同一表层符号，会直接破坏确定性解码并强制引入严格正的残余不确定性（$H(M \mid S, C) > 0$）。
2. **过细爆炸（一义一字扁平词海）：** 为每一个 `(算子, 载体域)` 组合分配全新符号，会使词表维护开销击穿有限认知与接口余量。
3. **结构化多态（帕累托甜蜜点）：** 由单一表层字形承载跨领域不变的结构算子（`Op`），而由上下文语境提供当前载体域（`Dom`），在 $k \ge 2$ 个领域间将算子描述长度从 $O(k)$ 严格压缩至 $O(1)$，同时保持纤维可分与跨域迁移的健全性。

为将真正的算子多态与表层歧义区分开，`CP1` 并置检验三类词法对象：

| 词法类型 | 目标字 | 结构特征 | 语境中可无损解码？（Law 1） | 跨域算子迁移健全？（Law 2） |
|---|---|---|---|---|
| **真多态算子字**（`算子 ⊥ 领域`） | `通、理、生、打、开、合、道` | 同一个不变量过程/关系算子贯穿物理、认知、社会与形式领域 | **是**（`FiberContextDisjoint`，$H(M \mid S, C) = 0$） | **是**（`operator_transfer_sound`，SVD-32 低秩轴与平行漂移一致） |
| **偶然同形 / 简繁合并字** | `花、白、干、别` | 无关词源或简体合并（`干/乾/幹`）偶然共享表层字形 | **是**（当语境分隔不同域时；Law 1 对称性） | **否**（`false_isomorphism_breaks_transfer`，同形碰撞破坏迁移） |
| **`v2.5.0` 规则 2 探针（`unmapped_yet`）** | `如` | 结构相似（`如同`）、举例（`例如`）与条件框架；在 [`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json) 中归位为 `unmapped_yet`（`依然未知`），绝非“死字” | **是**（5 折 CV 准确率 `0.833`，全组最高；本地语料 `32,704` 次出现） | **强结构对齐**（`parallel_shift_alignment = 0.1307`，$\tilde{\rho}_{1,\text{SVD32}} = 0.2580$） |

---

## 2. 全图落位：3 层 + 2 防火墙 + 1 正交面

| 架构席位 | 形式化锚点（`CharacterPolymorphism`） | 经验与工程产出（`experiments/character-polymorphism/`） | 在“见道”全图中的职责 |
|---|---|---|---|
| **Stratum 1 — 形式数学核** | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/Core.lean)（`0` 公理、`32` 定理）、[`InformationBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism/InformationBounds.lean)（标准三公理、`28` 定理）、[`CharacterPolymorphism.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean)（`7` 定理） | [`check_character_polymorphism.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py)、[`test_character_polymorphism_tampers.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/test_character_polymorphism_tampers.py)、[`character-polymorphism-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json) | 机检证明（`3457` Lake 任务、`67` authored 定理 / `166` 声明、`12/12` 篡改测试）语境解码、Slepian–Wolf 速率界、`算子 ⊥ 领域` 压缩与迁移、帕累托甜蜜点及四类失效边界 |
| **Firewall 1 — Rule 2 经验对应** | `StreamDisambiguated`、`finite_context_prefix_cannot_certify_disambiguation`、`context_underdetermination_firewall1_join` | `FB05`–`FB10`、窗口消融（$w \in \{1,2,5,10\}$）、`干/乾/幹` 简繁消融、`unmapped_yet`（`打/花/如`）、稀疏 PPMI 诚实负结果与词频混杂检验 | 有限通过前缀永不认证永恒无歧义；零命中或低频层永远记为 `unmapped_yet`（`依然未知`），永不妄判“死字” |
| **Stratum 2 — 经验提取与对齐工程** | `operator_transfer_sound` 对比 `accidental_homonym_decodable_yet_breaks_transfer` | [`corpus_loader.py`](../../../experiments/character-polymorphism/corpus_loader.py)、[`sense_annotations.json`](../../../experiments/character-polymorphism/sense_annotations.json)、[`extract_polysemy.py`](../../../experiments/character-polymorphism/extract_polysemy.py)、[`test_character_polymorphism.py`](../../../experiments/character-polymorphism/test_character_polymorphism.py)、[`polysemy_empirical_results.json`](../../../experiments/character-polymorphism/results/polysemy_empirical_results.json)、[`SUMMARY.md`](../../../experiments/character-polymorphism/results/SUMMARY.md) | 在 `401.6 万` 汉字语料上检验 Law 1 对称性与 Law 2 分离；区分合法 AI 跨域表征复用与同形伪同构误迁移 |
| **Firewall 2 — 评价独立性** | `LexicalEncodingDynamics`、`LexicalDisjointLaw`、`lexical_law_not_entails_normative_target`、`polysemy_firewall2_not_entails_evaluative_order` | 直接接合 `ParamIndep.cannot_entail` 与 `EvaluativeIndependence` | 哪怕具备完美语境消歧（$H(M \mid S, C)=0$）与最优算子压缩，也绝不蕴含 Stratum 3 的伦理关切或生生承诺 |
| **Stratum 3 — 开放规范提议（`生生`）** | 严格零 `lean_anchors`（schema 锁定）；结构对照见 `controlled_superposition_vs_accidental_collision_separation` | `FB01`（`道可道，非常道`）、`FB02`、`FB03`（王阳明岩中花树）、`FB04`（庄子`吾生也有涯`） | 诗歌与古典智慧刻意保留受控多义叠加（`4 < 7`），不将语言焊死为封闭的一对一词典（[`THEWAY.md`](../../../THEWAY.md)） |
| **正交翻译面 — 映射 `道理` 与跨会话合流** | 接合 `Becoming.Kernel.Modal`、`FiniteCounting`、`GenerativeViability`、`ProbabilityCore.RelativeEntropyDPI`、`SeeingTheWay.Glyphs.«穿透明律»` | [`NEON-LOG.md`](../../../experiments/character-polymorphism/NEON-LOG.md) | 与 `K1/K3/K5/K6`、`a3092101`（`v2.5.0`）、`CGG4/7`、`BC1`、`LU1` 及 `NDB1` 完成 Wave D 协同 |

---

## 3. Stratum 1 — 形式数学核（`CharacterPolymorphism`）

`CharacterPolymorphism` 遵循全仓单一根 `lakefile.toml` 规范（不新建独立 `lakefile.toml`，不触碰任何冻结核目录），分为两层核心模块与一个总合根模块。

### 3.1 模块 A：`CharacterPolymorphism.Core`（`0` authored 公理 `[]`，零 Mathlib）

仅导入 `Becoming.Kernel.Modal`、`Becoming.Kernel.FiniteCounting`、`Becoming.PremiseRecognition`、`Becoming.EvaluativeIndependence` 与 `GenerativeViability.Core`（`0` authored 公理 `[]`、`0` Mathlib、`0` `sorry`、`0` 警告）。

#### 定律 1A — 语境旁息解码与混淆下界

| 声明名称 | 精确作用与形式核接合 |
|---|---|
| `FiberContextDisjoint q Valid` | 纤维语境互斥核心谓词：$\forall m_1, m_2, c,\; q(m_1) = q(m_2) \to \mathrm{Valid}(m_1, c) \to \mathrm{Valid}(m_2, c) \to m_1 = m_2$。 |
| `ContextualDecodeExact D q Valid` | 确定性语境解码完备性：$\forall m, c,\; \mathrm{Valid}(m, c) \to D(q(m), c) = \mathrm{some}\;m$。 |
| `exactSummary_sense_join` | 经由 `senseLive Valid` 与 `charContextSummary q` 直接接合 `Becoming.Kernel.Modal.exactSummary_iff_fibers`：`ExactSummary (senseLive Valid) (charContextSummary q)` 成立当且仅当同形义项在共境下满足 `ContextEq`（等价于 `(Valid m₁ c ↔ Valid m₂ c) ∧ (Valid m₁ c → m₁ = m₂)`）。 |
| `exactSummary_implies_fiberContextDisjoint` | 任何精确 `senseLive` 摘要必蕴含 `FiberContextDisjoint q Valid`。 |
| `contextualDecodeExact_implies_fiberContextDisjoint` | 任何精确语境解码器必迫使 `FiberContextDisjoint`，直接由 `Becoming.Kernel.Modal.judge_alike_on` 证得。 |
| `decodeList` 与 `decodeList_exact_iff_fiber_disjoint` | 可执行的有限义项列表解码器（`List.find?`）及其精确充要定理：`decodeList` 无损恢复列表中一切有效义项，当且仅当同形有效义项永不共享语境。 |
| `PolysemyConf`、`ProperPolysemyColoring`、`PairwiseConfusable` | 语境混淆图（`m₁ = m₂ ∨ ∃ c, Valid m₁ c ∧ Valid m₂ c`）、正常着色与两两可混淆义项团（clique）。 |
| `confusability_coloring_iff_disjoint` | `ProperPolysemyColoring q Valid ↔ FiberContextDisjoint q Valid`。 |
| `confusable_clique_inventory_lower_bound` | 任何无重复两两可混淆义项团在 `FiberContextDisjoint` 下映射到字表 `charAlphabet`，必满足 `clique.length ≤ charAlphabet.length`；直接调用 `Becoming.Kernel.FiniteCounting.card_lower_bound_of_pairwise_sep`，`0` 公理且不要求 `M` 具可判定相等。 |

#### 定律 2A — 算子 $\perp$ 领域因子分解、压缩、迁移与帕累托甜蜜点

| 声明名称 | 精确作用与形式核接合 |
|---|---|
| `OpDomSense Op Dom`、`HomonymTable`、`polyDescLen`、`homonymDescLen` | 正交义项乘积 `Op × Dom`（`polyDescLen := opCost + domCost`）对比非分解同形表（`homonymDescLen := k * opCost + domCost`）。 |
| `poly_compression_strict_saving` | 对任意 $k \ge 2$ 个域及 $0 < \mathrm{opCost}$，严格成立 `polyDescLen opCost domCost < homonymDescLen k opCost domCost`（$O(k) \to O(1)$ 严格压缩节省）。 |
| `OperatorAction`、`FactorsThroughOp`、`decodePoly`、`CrossDomainTransfer` | 域索引算子语义 `apply : Op → Dom → Out`、算子轴分解编码 `q (o, d) = encodeOp o` 与分解解码器 `decodePoly decodeOp domOf`。 |
| `operator_transfer_sound` | 若 `FactorsThroughOp q encodeOp` 且 `decodeOp (encodeOp o) = some o`，则 `decodePoly` 满足 `CrossDomainTransfer`：在域 `d₁` 观察到的字形可无损迁移至任意新域 `d₂` 并保持 `OperatorAction`。 |
| `CharSystem`、`polysemy_pareto_sweet_spot_sandwich` | 直接调用 `GenerativeViability.boundary_sweet_spot_sandwich`：当过粗划分 `O_coarse` 击穿消歧余量、过细一对一划分 `O_fine` 击穿单调字表维护余量（`R_max < floor + inventoryDraw O_fine`）时，任何可行精化划分 `O_star` 必严格居于内部：`classCount O_coarse < classCount O_star < classCount O_fine`。 |
| `SweetSpotWitnessSummary`、`polysemy_sweet_spot_witness` | 在 `fourSenseList`（`2` 算子 × `2` 领域、`floor = 0, R_max = 6`）上的构造性非空见证：`partCoarse`（1 字）消歧失败（`7 > 6`），`partFine`（4 字）维护失败（`8 > 6`），多态方案 `partPolyStar`（2 个算子索引字）可行（`5 ≤ 6`），严格落在 `1 < 2 < 4` 之间。 |

#### 零公理核心中的四类失效边界

| 失效边界 | 精确 Lean 声明 | 已证障碍或分离 |
|---|---|---|
| **FB1 · 纤维碰撞** | `collision_refutes_deterministic_decoder`、`collision_refutes_closed_cert` | 两个不同义项共享表层字与有效语境时，证伪**一切**确定性解码器（`merged_refutes_judge`），并经由 `Becoming.Kernel.Modal.agree_refutes_closed_cert` 证伪任何 `(q, c)`-摘要封闭证书同时健全且完备。 |
| **FB2 · 语境欠决定与防火墙 1** | `context_underdetermination_breaks_decoding`、`StreamDisambiguated`、`finite_context_prefix_cannot_certify_disambiguation`、`context_underdetermination_firewall1_join` | 若可观测语境投影 $\pi_C : C_{\text{full}} \to C_{\text{obs}}$ 合并了区分同形义项的完整语境，一切 $\pi_C$-可测解码器必败；有限通过前缀只给出 `.u`（未决）而非 `.t`，永不认证永恒 `StreamDisambiguated`（接合 `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`）。 |
| **FB3 · 伪同构与防火墙 2** | `RespectsTransfer`、`false_isomorphism_breaks_transfer`、`accidental_homonym_decodable_yet_breaks_transfer`、`LexicalEncodingDynamics`、`LexicalDisjointLaw`、`lexical_law_not_entails_normative_target`、`polysemy_firewall2_not_entails_evaluative_order` | 不同算子被同形合并时证伪 `RespectsTransfer`；`accidentalHomonymTable` 满足 Law 1（`FiberContextDisjoint`）**却**证伪 Law 2 跨域迁移；参数无关的 `LexicalDisjointLaw` 永不蕴含 Stratum 3 规范目标（接合 `ParamIndep.cannot_entail` 与 `EvaluativeIndependence.bothSupported_preference_not_entails`）。 |
| **FB4 · 受控高维叠加 vs 意外碰撞** | `MultiSenseUtility`、`CollisionLosesUtility`、`ControlledSuperpositionGain`、`collision_loses_utility`、`classicalSuperpositionModel`、`controlled_superposition_vs_accidental_collision_separation` | 将有意为之的诗性/古典多义叠加（`c_poem = true`，效用 `7 > 4` 高于单义解）与操作语境中的破坏性意外碰撞（`c_ops = false`，效用 `1 < 4` 且不可确定解码）严格分离。 |

---

### 3.2 模块 B：`CharacterPolymorphism.InformationBounds`（Mathlib + `ProbabilityCore.RelativeEntropyDPI`，标准三公理）

导入 `Mathlib.Analysis.SpecialFunctions.Log.Basic`、`Mathlib.Tactic`、`ProbabilityCore.RelativeEntropyDPI` 与 `CharacterPolymorphism.Core`（仅标准公理 `[propext, Classical.choice, Quot.sound]`）。

- **核心定义：** `shannonEntropy`、`condEntropy`（$H(M \mid C)$）、`condEntropyGivenChar`（$H(M \mid S, C)$）、`mutualInfo`（$I(M; C) = D_{\mathrm{KL}}(p \mathbin{\|} p_M \otimes p_C)$）、`activeFiber`、`maxFiberCard`。
- **定律 1B — Slepian–Wolf 条件化与相对熵 DPI：**
  - `condEntropy_nonneg`：$0 \le H(M \mid S, C)$。
  - `shannonEntropy_sub_condEntropy_eq_mutualInfo`：$H(M) - H(M \mid C) = I(M; C)$。
  - `mutualInfo_nonneg` 与 `condEntropy_le_marginal`：$0 \le I(M; C)$ 及 $H(M \mid C) \le H(M)$（经 `ProbabilityCore.klDiv_nonneg` 证得）。
  - `condEntropy_given_char_le`：$H(M \mid S, C) \le H(M \mid C)$。
  - `mutualInfo_char_le_sense`：$I(S; C) \le I(M; C)$，直接调用 `ProbabilityCore.RelativeEntropyDPI.divergence_push_le`。
  - `slepian_wolf_zero_rate_iff_fiber_disjoint` 与 `slepian_wolf_zero_rate_iff_core_fiber_disjoint`：精确充要定理 $H(M \mid S, C) = 0 \iff \text{Core.FiberContextDisjoint } q\;(\text{正质量支集})$。
  - `slepian_wolf_fiber_rate_bound`：$H(M \mid S, C) \le \log(\mathrm{maxFiberCard})$，并联立 $H(M) - H(M \mid C) = I(M; C) \ge 0$。
- **碰撞正熵与定律 2B 正交可加性：**
  - `collision_implies_pos_condEntropy`：任意正概率纤维碰撞强制导致严格正条件熵 $0 < H(M \mid S, C)$。
  - `binary_collision_pos_entropy_witness`：等概率二元碰撞的具体见证，$H(M \mid S, C) = \log 2 > 0$。
  - `orthogonal_factorization_entropy_additivity`：对独立乘积分布 $p(o, d) = p_O(o) p_D(d)$，联合熵严格满足可加性 $H(Op, Dom) = H(Op) + H(Dom)$，且当字形编码 `Op`、语境承载 `Dom` 时，残余条件熵严格归零 $H(M \mid S, C) = 0$。

### 3.3 根模块 `CharacterPolymorphism.lean` 与校验门禁

[`CharacterPolymorphism.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/CharacterPolymorphism.lean) 定义结构化记录 `MasterSynthesisWitness` 并证明 `character_polymorphism_master_synthesis`，以无扁平元组的方式联合帕累托甜蜜点见证（`1 < 2 < 4`）、严格 $O(k) \to O(1)$ 压缩、偶然同形分离、二元碰撞熵（$\log 2 > 0$）、防火墙 2 评价独立性、受控叠加间距、Slepian–Wolf 速率上界与零速率充要条件以及正交熵可加性。

[`check_character_polymorphism.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/check_character_polymorphism.py) 强制执行 Gate 2（零未用 `_h...` 前提）、Gate 3a（禁止空壳防火墙签名）、Gate 3b（禁止裸 $n \ge 4$ 合取拼接证明）、Gate 4（`SCOPE >= 80` 且显式声明经验局限墙）、零本地路径泄漏、零禁用词/市场词、对 `Core` 传递依赖做 BFS 禁绝 Mathlib，以及核环境 `collectAxioms` 审计。实时 `lake +leanprover/lean4:v4.30.0-rc2 build CharacterPolymorphism`（`3457` 项任务、`0` 错误、`0` 警告、`0` `sorry`）、`--with-tampers`（`12/12` 篡改测试通过）与 `--check-only` 均已**通过**，生成核收据 [`character-polymorphism-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/character-polymorphism/character-polymorphism-verification.json)（`status: "passed"`、`tampers_checked: true`、`67` 条 authored 定理 / `166` 条 authored 声明：`Core` `32` 条定理常量且 `0` 公理 `[]`，`InformationBounds` `28` 条定理常量且仅 `[Classical.choice, Quot.sound, propext]`，`CharacterPolymorphism` `7` 条 authored 定理）。

---

## 4. Firewall 1 — Rule 2 经验对应（`PremiseRecognition` 与语料失效墙）

Stratum 1 的 Lean 定理只对满足前提的系统成立，定理本身从不担保现实中文语料或神经网络模型自动满足纤维互斥或严格 `Op × Dom` 独立性。形式上，`finite_context_prefix_cannot_certify_disambiguation` 与 `context_underdetermination_firewall1_join` 直接接合 `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`：有限通过前缀永不输出永恒绿灯 `.t`，只输出未决 `.u`。

M2 实证结果（[`polysemy_empirical_results.json`](../../../experiments/character-polymorphism/results/polysemy_empirical_results.json)、[`SUMMARY.md`](../../../experiments/character-polymorphism/results/SUMMARY.md)）将所有失效墙与诚实负结果前置保留：

1. **语境欠决定与窗口消融（$w \in \{1, 2, 5, 10\}$）：**
   - 跨全部 11 个目标字，窄词组窗口（`w=1` 均值 5F 准确率 `0.6756`；`w=2` 为 `0.6712`）略高于宽词袋窗口（`w=5` 为 `0.6414`；`w=10` 为 `0.6229`），反映汉语复合词消歧高度集中于紧邻左右字（`L1/R1`），而在精炼文言中拉宽窗口会引入语域背景稀释。
   - 但窄截断在对称句架上仍真实触发失效边界 2：在 **`FB08_truncated_context_open_close`**（`外之物：如此花樹在深山中自开自落，於我心亦何相關？`）中，`w=1` 仅见 `自_自`，无法区分花木绽放与空间开启，直至扩窗读到 `花樹` 才得以解开。
2. **简繁合并消融（`干` / `乾` / `幹`）：**
   - 规范化合并后的 `干`（`1,768` 次，`m=5`，$\tilde{\rho}_1 = 0.0444$）拆回原始字形后暴露严重语域偏斜：原始 `干`（`698` 次，`m=5`，$\tilde{\rho}_1 = 0.0444$）、原始 `乾`（`883` 次，`m=4`，$\tilde{\rho}_1 = 0.0367$，在 `vernacular_dialogue` 中为 `0` → `unmapped_yet`）、原始 `幹`（`187` 次，`m=3`，$\tilde{\rho}_1 = 0.0290$，在 `modern_formal_alignment` 与 `vernacular_dialogue` 中均为 `0` → `unmapped_yet`）。
   - 原文碰撞例 **`FB05_simplified_merger_gan_qian`**（`大哉干元，萬物資始，乃統天。`）与 **`FB06_simplified_merger_gan_trunk`**（`貞者，事之干也。`）记录了同一部《周易》文献中不同词源（`乾` 与 `幹`）被简体并为一字的直接冲突。
3. **Rule 2 稀疏/零命中 `unmapped_yet`（`依然未知`）边界（`min_domain_count = 5`，绝不判“死字”）：**
   - 严格遵循 Ren 12 月 5 日[无死字原则](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)，所有零命中或低于阈值层均显式标注为 `unmapped_yet`，绝不外推单样本质心或当垃圾删除：
     - `打`：`classical_medicine_history = 0`、`classical_poetry_lit = 1`（有效域数 `m=3`）。
     - `花`：`vernacular_dialogue = 1`（有效域数 `m=4`）。
4. **`如`（`daoli-glyph-dag.json` `v2.5.0 unmapped_yet`）实证探针：**
   - `如` 在本地语料 5 大领域共出现 **`32,725`** 次（`m=5`），预测 1 五折 CV 准确率达 `0.833`（置换零模型 `0.325`；$\hat{H}_{\text{norm}} = 0.817$ 对比零模型 `0.907`），`parallel_shift_alignment = 0.1297`，$\tilde{\rho}_{1,\text{SVD32}} = 0.2525$，未投影 $\tilde{\rho}_1 = 0.0498$（零模型 `0.0297`），锚定原文 **`FB09_unmapped_yet_ru_simile_cond`**（`如是我聞：`）与 **`FB10_unmapped_yet_ru_rutong`**（`经验接触与对齐护轨器）的落地——把如同素数一样本来就在那里的延续、盲区、暗耗`）——强力印证 `v2.5.0` 拒绝把 `如` 划为“死字”的正确性。
5. **稀疏 PPMI 诚实负/临界结果与词频混杂审计：**
   - 未降维的 `1,200` 维稀疏 PPMI 指标在 $n=7$ vs $n=4$ 上均**未**达到 $p < 0.05$：$\tilde{\rho}_1$（$p = 0.1061$）、超零模型增量（$p = 0.1606$）、均值两两余弦（$p = 0.2182$）、留一域迁移余弦 LODO（$p = 0.3030$），主因在于跨越两千年的文言（`於/之/也`）与现代技术汉语（`的/与/通过`）使表层稀疏共现词近乎正交。
   - 在全部 11 字上，`parallel_shift_alignment` 与 `log(corpus_count)` 的 Spearman 相关为 `+0.8727`（`rho_tilde_1_svd32` 为 `+0.5273`），已诚实记录为部分估计方差混杂因子。**关键同频控制检验**：在 `count >= 1,500` 且 `m=5` 的匹配子集（`poly6` `{通,理,生,开,合,道}` vs `hom3` `{白,干,别}`）中，`rho_tilde_1_svd32`（`0.2808` vs `0.2108`，精确置换 $p = 0.0238$，$U = 17/18$，$r = +0.889$）与 `parallel_shift_alignment`（`0.1061` vs `0.0514`，精确置换 $p = 1/84 = 0.0119$，$U = 18/18$，$r = +1.000$）双双保持分离；且低频多态字 `打`（`251` 次）在 `rho_tilde_1_svd32`（`0.3164`）上仍高于全部 4 个同形对照组（最高仅 `0.2385`）。

---

## 5. Stratum 2 — 经验提取流水线与 AI 对齐工程意义

### 5.1 可复现纯标准库流水线（`experiments/character-polymorphism/`）

| 文件 / 产出 | 功能 | 验证状态 |
|---|---|---|
| [`corpus_loader.py`](../../../experiments/character-polymorphism/corpus_loader.py) | 加载本地 5 域 `685` 份文献（`4,037,074` 汉字）；清洗 MediaWiki 转换标记与 CSS 噪点；处理双字体映射（`開→开`、`別→别`、`{乾,幹}→干`） | 纯 Python `3.11.2` 标准库（`-B -O`），零第三方包、零网络 |
| [`sense_annotations.json`](../../../experiments/character-polymorphism/sense_annotations.json) | 11 目标字 `265` 条 + `如` 探针 `24` 条 + 失效边界 `10` 条（共 `299` 条原文） | 100% 机检核实为所引本地文件的精确子串 |
| [`extract_polysemy.py`](../../../experiments/character-polymorphism/extract_polysemy.py) | 无监督 IDF + Gram SVD（`dim=32`），计算预测 1（5F/LOO CV、球面 k-means $\hat{H}$、置换零模型、$w \in \{1,2,5,10\}$）、预测 2（$\rho_1$、$\tilde{\rho}_1$、SVD-32 $\tilde{\rho}_1$、两两/LODO 余弦、平行漂移对齐、频域匹配零模型）及精确 $\binom{11}{4}=330$ 置换/MWU 检验 | `--seed 20261205 --check` **EXIT 0** |
| [`test_character_polymorphism.py`](../../../experiments/character-polymorphism/test_character_polymorphism.py) | 端到端 `-B -O` 测试集（零裸 `assert`）：原文锚定、零标签泄漏、简繁消融、`unmapped_yet` 卫生、确定性复现 | **12/12 通过（EXIT 0）** |
| [`results/polysemy_empirical_results.json`](../../../experiments/character-polymorphism/results/polysemy_empirical_results.json) 与 [`results/SUMMARY.md`](../../../experiments/character-polymorphism/results/SUMMARY.md) | 冻结经验产出（`schema: character-polymorphism-empirical/1`）与结果总表 | `--check` 校验一致 |

### 5.2 实证结果：预测 1（Law 1 对称性）与预测 2（Law 2 分离）

穷举全部 $\binom{11}{4} = 330$ 种精确分组，比较真多态算子组（$n=7$：`通、理、生、打、开、合、道`）与偶然同形对照组（$n=4$：`花、白、干、别`）：

| 检验 / 指标 | 多态均值（$n=7$） | 同形均值（$n=4$） | 精确置换 $p$（单侧 / 双侧） | MWU $U$ / 28（$r$） | 结构结论 |
|---|---:|---:|---:|---:|---|
| **P1 · `cv5_accuracy`**（Law 1 对称性） | `0.6607` | `0.6596` | `0.4848` / `1.0000` | `17.0`（`+0.214`） | **印证预注册 Law 1 对称性**：两组皆远高于零模型（`0.271`–`0.349`），且组间无分离 |
| **P1 · `loo_accuracy`** | `0.6607` | `0.6800` | `0.7121` / `0.6091` | `12.0`（`-0.143`） | 与 Law 1 对称性一致 |
| **P2 · `rho_tilde_1_svd32`**（Jacobi SVD-32） | **`0.2859`** | `0.1679` | **`0.0061` / `0.0061`** | **`27.0`（`+0.929`）** | **强 Law 2 分离**（2/330 精确；同频 `m=5` 子集保持 $p=0.0238$） |
| **P2 · `parallel_shift_alignment`** | **`0.0982`** | `0.0433` | **`0.0091` / `0.0091`** | **`26.0`（`+0.857`）** | **强 Law 2 分离**（3/330 精确；同频 `m=5` 子集保持 $p=0.0119$；已注明 Spearman `+0.8727` 词频混杂） |
| **P2 · `rho_tilde_1`**（未投影稀疏 PPMI） | `0.0483` | `0.0366` | `0.1061` / `0.1788` | `17.0`（`+0.214`） | 诚实临界/负结果（$p \ge 0.05$） |
| **P2 · `mean_pairwise_cosine`**（稀疏） | `0.0371` | `0.0318` | `0.2182` / `0.4303` | `16.0`（`+0.143`） | 诚实负结果（$p \ge 0.05$） |
| **P2 · `lodo_transfer_cosine`**（稀疏） | `0.0674` | `0.0599` | `0.3030` / `0.5636` | `14.0`（`0.000`） | 诚实负结果（$p \ge 0.05$） |

### 5.3 AI 对齐工程意义：合法表征复用 vs 同形伪同构误迁移

在 AI 对齐与机理可解释性（mechanistic interpretability）中，跨领域复用共享内部方向与安全护栏（例如把在域 A 学到的约束迁移到域 B）直接受 **Law 1 与 Law 2 之分**支配：

- **合法跨域迁移（`operator_transfer_sound`）：** 当一个符号、神经元方向或护栏表征的是与载体域 `Dom` 正交的不变量算子 `Op` 时，换入新领域语境即可按 $O(1)$ 描述开销无损迁移策略语义。
- **伪同构 / 同形误迁移（`accidental_homonym_decodable_yet_breaks_transfer`、`FB07` `白马非马`）：** 某个表层符号或代理特征完全可以在各自单域内取得极高解码精度（满足 Law 1），却在跨域时把互不相关的算子混为一谈（违背 Law 2）。误把表层符号重合当成算子同构，就会引发静默的跨域对齐崩塌——这正是代理捕获与商盲在语言表征层面的直接对应。

---

## 6. Firewall 2 — 评价独立性（`ParamIndep` / `not_entails`）

任何纯粹的词法、分布或信息论规律，都永远推不出“应当”：

- **`LexicalEncodingDynamics` 与 `LexicalDisjointLaw`：** 将编码映射 `q : M → S` 与语境有效性 `Valid : M → C → Prop` 封装为独立于规范参数 `v : V` 的结构动力学。
- **`lexical_law_not_entails_normative_target`：** 直接调用 `Becoming.Kernel.Modal.ParamIndep.cannot_entail` 证明：凡不随参数变化的词法律，只要在某见证 `(d, v)` 成立，就绝不蕴含允许反参数 `v₀`（`¬ Target v₀`）的规范目标 `Target : V → Prop`。
- **`polysemy_firewall2_not_entails_evaluative_order`：** 将 `LexicalDisjointLaw polysemyLexicalWitness` 直接接合 `Becoming.EvaluativeIndependence.bothSupported_preference_not_entails`——即便语言满足无损纤维互斥，并联立 `StrictOrder` 与 `StrictParetoMonotone`，也永不蕴含偏好双侧存续（`BothSupported`）而非塌缩态的伦理排序。

---

## 7. Stratum 3 — 开放规范提议（`生生` / `THEWAY.md`）

> *Schema 铁律：* Stratum 3 规范提议在 `wisdom-ir.json` 中严格保留 **零 `lean_anchors`**；伦理方向公开立于动力学之旁，永不伪装为定理强制。

古典汉语与哲学智慧为何拒绝把语言焊死成刚性的一义一字工程码表？[`THEWAY.md`](../../../THEWAY.md) 写出了其中的生生方向：

> 万物相异而相成，相成而复生其异。和非归一，异非相离。生其所未生，而不绝其所由生。

失效边界 4 的四段原文见证——**`FB01_classical_superposition_daokedao`**（`道可道，非常道`）、**`FB02_classical_superposition_heshanggong`**（`〈谓经术政教之道也。〉`）、**`FB03_poetic_philosophical_flower_mind`**（王阳明南镇观花将植物之花与心目显现并置共振）以及 **`FB04_classical_life_boundary_zhuangzi`**（`吾生也有涯，而知也无涯`，兼摄自然寿限与生命展开）——共同展示了 `controlled_superposition_vs_accidental_collision_separation`（`4 < 7` 对比 `1 < 4`）所刻画的活态空间：诗性与古典智慧有意保有受控的多义共振，以保持未生之可能的敞开，而非把语言封闭成不再演化的终极字典。

---

## 8. 正交翻译面与跨会话全景合流

在正交翻译面（`WISDOM-KERNEL.zh.md` / `DAOLI-ROSETTA.zh.md`）上，`CP1` 严格遵守三层权威次序（**Tier 1** 已验 Lean 签名 $\succ$ **Tier 2** 受控中英陈述 $\succ$ **Tier 3** 非规范文言简铭），并与仓内六条并行主线精确咬合：

1. **`WISDOM-KERNEL.md`、`DAOLI-ROSETTA.md` 与 `SeeingTheWay.Glyphs.«穿透明律»`：**
   - `exactSummary_sense_join` 与 [`SeeingTheWay.Glyphs.«穿透明律»`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way/SeeingTheWay/Glyphs.lean)（`通[q, L] ↔ ∀ s t, q s = q t → 同[L] s t`，即 `Becoming.Kernel.Modal.exactSummary_iff_fibers`）形成镜像对应。
   - 在编译核槽位上，`CP1` 直接落位于 **`K1`**（商盲：`agree_refutes_closed_cert`、`exactSummary_iff_fibers`）、**`K3`**（`GenerativeViability.boundary_sweet_spot_sandwich`）、**`K5`**（有限计数下界：`card_lower_bound_of_pairwise_sep`）与 **`K6`**（`ProbabilityCore.RelativeEntropyDPI.divergence_push_le`）。
2. **`a3092101`（`daoli-glyph-dag.json` `v2.5.0`，提交 `4acbaf003f` / `372db45a88`）：**
   - 直接对齐 `v2.5.0` 的 `54` 字 `lexical_substrate` 中新增的 `"unmapped_yet": "如"`（[`daoli-glyph-dag.json`](../results/data/daoli-glyph-dag.json)），以 `32,725` 次真实语料出现实证确认 `如`/`如同`/`例如` 具备强语境规则性与跨领域对齐，而非“死字”。
3. **`CGG4`（[`PluralClassicalGrammar.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Empirical/PluralClassicalGrammar.lean)）与 `CGG7`（`FormalChineseContract`）：**
   - `CGG4` 证明无语境单义绝对论在先秦诸子文献间必然矛盾（`single_mapping_inconsistent_across_traditions`、`ruo_single_mapping_inconsistent`），而按传统/语境索引 `(Tradition, CoreGlyph) → ClassicalSense` 可恢复完全健全性（`context_indexed_gloss_sound`），并区分了 `RolePred`、`GfpRedup`、`Putative` 与 `DistCross` 等古典句法算子。
   - `CP1` 为此补上一般性的信息论（Slepian–Wolf）、组合代数（`算子 × 领域`）与帕累托甜蜜点定律，说明语境索引多态不仅是历史事实，更是数学上最优的有限编码策略。
4. **`BC1`（[`BOUNDARY-CALCULUS-AND-WORDS.zh.md`](BOUNDARY-CALCULUS-AND-WORDS.zh.md)、`BoundaryCalculusCore`）：**
   - `BC1` 将 65 个人类情感与关系核心词映射到 6 层边界 × 12 种边界算子，并借 `agree_refutes_closed_cert` 证明仅读底层余量的检查器对高阶崩塌必然失明（`reserve_only_checker_blind_to_higher_order_collapse`）。
   - `CP1` 在词法基底层面给出互补刻画：只要满足纤维互斥，单字即可无损承载跨领域算子；一旦发生纤维碰撞，表层封闭检查器同样必然失明（`collision_refutes_closed_cert`）。
5. **`LU1`（`DaoliGrammar` 全仓单一 `lakefile.toml` 收拢）：**
   - `CP1` 严格恪守 `LU1` 的单一根 `lakefile.toml` 铁律（零独立 `lakefile.toml`、零未登记孤岛），并将所有全局热点登记（`lakefile.toml`、`periphery-manifest.json`、`FOUNDATION-FREEZE-v1.json`）延后至 Wave A（`LU1`）与 Wave C（`SK1`）落主线之后统一汇入。
6. **`NDB1`（`NON-DOMAIN-STRUCTURAL-BASIS-SPEC.zh.md`，`(字, 位)` + `零字位`）与 `CC1` Wave D 双生合流：**
   - 在 `CC1` 排定的落线序列（`Wave A1 LU1 → Wave A2 CFP5/6 → Wave B → Wave C SK1/TW → Wave D`）中，**`CP1`（`polysemy-laws`）与 `NDB1` 互为经验—形式双生半体**：
     - **`NDB1`（非领域结构位型底座）：** 彻底摒弃西方词类，以汉语原生 `(字, 位) + 零字位` 位型核结合 Erlangen 变换不变层级（`G0–G5`）与单向三层边界律（`Tier A（域无关结构算子）→ Tier B（动）→ Tier C（域）`），诊断出 **16 个跨 Firewall-2 双面字**（现行 54 基底内的 `当、则、为、上、而、以、故、可、必` 加上外部 `宜、应、勿、宁、微、诚/信、常`）与 **8 个被窄领域劫持的 Tier B 过程字**（`退、易、聚、破、显、隐、源、开`）。
     - **`CP1`（解码、压缩与迁移数学律）：** 提供精确的 `FiberContextDisjoint`、Slepian–Wolf（$H(M \mid S, C) = 0$）与正交 `算子 × 领域` 定理，为 `NDB1` 的诊断划出严格的数学分水岭：**跨不相交位型或跨载体域的算子复用**（如 `开、合、通、理`）属于合法且压缩最优的多态（`poly_compression_strict_saving`、`operator_transfer_sound`）；而**同位碰撞**（如 `当[↔]` vs `当[now]` vs `当[O]`，或简体合并 `干/乾/幹`）则构成违背 `FiberContextDisjoint` 的可混淆团，直接触发正碰撞熵（`collision_implies_pos_condEntropy`）、迁移失真（`false_isomorphism_breaks_transfer`）与 Firewall-2 伦理偷渡！
