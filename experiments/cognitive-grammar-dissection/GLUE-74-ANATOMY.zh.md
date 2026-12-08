# `strict_glue` 74 字解剖报告（Cognitive Grammar Spec v1 · CGG2）

> **范围与底本**：本报告依据 `SPEC-V1-SCHEMA.json` 与 `glue_74_ground_truth.json`（提取自 `daoli-glyph-dag.json` 全部 `74` 个 `strict_glue` 字符：`一三上下不与且两为乃之二于互亦仅仍从以众低假先全六其凡则单即可各后唯四在多大如小少已常当得必或所故方无既早晚更有未每然由皆相真终者而能自至若虽足非高`），并对照 `PRC2` 仓内 `guarded_alignment/zh_grammar.py`（提交 `767fc52789` 第 `1..260` 行 `ParticleKind` / `RoleSlot` / `ConstructionKind` 枚举），完成逐字 74/74 形式分类与编译器处置方案。

## 1. 四类总览与编译器处置摘要

| 类别 ID | 中文类目 | 字数 | 占比 | 衍生定义频次 (`derived`) | 定理章节频次 (`theorems`) | 原生签名预览频次 (`signature`) | 编译器处置策略 |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `Class_I_CognitiveCombinator` | 第一类：一等认知组合子 | 28 | 37.8% | 566 | 423 | 40 | 升级为 `C1..C5` 一等组合子 / 逻辑与模态算子 |
| `Class_II_BindingAndContext` | 第二类：指涉绑定与语境标记 | 10 | 13.5% | 354 | 160 | 12 | 降格为变量绑定、角色槽位与 `S4_CONTEXT` 语境索引 |
| `Class_III_QuantityOrderTemporal` | 第三类：数量、序阶与时态体貌 | 29 | 39.2% | 330 | 190 | 22 | 锚定 `S3_SCALE` 度量序阶与 `S4_CONTEXT` 时态体貌 |
| `Class_IV_RhetoricalSurface` | 第四类：域无关篇章与体貌结构算子 | 7 | 9.5% | 14 | 33 | 0 | 显式保留为结构/推论/体貌/让步算子（`如` 保留于 `unmapped_yet`） |
| **合计** | **全部 `strict_glue`** | **74** | **100.0%** | **1264** | **806** | **74** | **零遗漏、零重复全覆盖** |

**关键定量发现**：
- **结构语义集中度极高**：`Class_I`（28 字，37.8%）独占了全部原生签名预览频次的 **40/74** 与衍生定义频次的 **566/1264**；`Class_IV`（7 字，9.5%）在 `61` 条原生签名预览样本中出现 **0** 次，依 `AGENTS.md` Rule 2 与 `CROSS-SESSION-HANDOFF.md` 属于该有限样本窗下的未测边界或篇章/体貌/让步结构算子，不得视作无语义「死字」或空填料抹除。
- **PRC2 既有覆盖**：在 `zh_grammar.py` 的 `ParticleKind` 枚举中，有 **20** 个单字结构算子已获得显式枚举类型（其中 14 个落入 `Class_I`，6 个落入 `Class_II`），仍有 **54** 个 `strict_glue` 字符尚无单字 `ParticleKind` 精确对应。

## 2. 74 字逐字解剖全表（按四类分组）

> 频次列格式为 `derived / theorems / treatise_40 / signature_preview`，严格逐字引自 `glue_74_ground_truth.json`。

### 第一类：一等认知组合子（`Class_I_CognitiveCombinator`）（共 28 字）

*投影（`所/能/者/自`）、耦合与复合（`而/相/互/与`）、逻辑联结与量词（`不/非/无/且/或/则/即/若/凡/全/各/每/皆/有/唯/假/真`）、模态（`必/可/得`）。*

| # | 字 | 语料频次 (`def/thm/t40/sig`) | 目标域/组合子代数 | 形式签名 / 脱糖规则 | PRC2 `ParticleKind` | 归类依据与编译器处理 |
| ---: | :---: | :---: | :--- | :--- | :---: | :--- |
| 5 | **不** | 55 / 40 / 0 / 2 | `C5_COMPOSE_MODAL`, `S2_STRUCTURE` | `C5_NEG: λ P x. ¬ P x (boolean/propositional negation)` | `BU` | 一等逻辑否定组合子，将谓词或命题映射为其否定 ¬P，需升级为 C5_COMPOSE_MODAL 核心算子。 |
| 6 | **与** | 47 / 40 / 0 / 1 | `C5_COMPOSE_MODAL`, `S0_CARRIER` | `C5_COUPLE: A ∧ B \| A × B (symmetric conjunction/product; overload: comitative 'with')` | `YU_WITH` | 主要作并列合取 ∧ 或双侧载体/通道积 ×，在编译器中按上下文槽位消歧为 C5 合取或伴随参数绑定。 |
| 7 | **且** | 11 / 7 / 0 / 3 | `C5_COMPOSE_MODAL` | `C5_CONJ: P ∧ Q (logical conjunction; prose overload: 'moreover' -> discourse_relator)` | `QIE` | SPEC-V1 显式列出的一等合取组合子 ∧，编译时直接构造联言命题或双约束交集。 |
| 14 | **互** | 19 / 7 / 0 / 1 | `C5_COMPOSE_MODAL`, `C1_PROJ` | `C5_MUTUAL: λ R x y. R x y ∧ R y x (symmetric/reciprocal coupling)` | — | 双向对称耦合组合子，把单向关系 R 提升为互耦或对称交互算子，归入 C5_COMPOSE_MODAL。 |
| 22 | **假** | 2 / 4 / 0 / 0 | `C5_COMPOSE_MODAL`, `S2_STRUCTURE` | `C5_HYP_OR_FALSE: Hyp P → Q (counterfactual/suppose) \| ⊥ (false positive)` | — | 表示虚妄极性 ⊥（假判）或反事实假设前提引入 Hyp，作为逻辑极性与前提构造算子进入 C5_COMPOSE_MODAL。 |
| 24 | **全** | 12 / 16 / 0 / 7 | `C5_COMPOSE_MODAL`, `S3_SCALE` | `C5_FORALL_TOTAL: ∀ x, P x \| Total(R) (universal/total quantifier)` | — | 高频全称与全域覆盖算子（签名预览 7 次），在编译中直接映射为全称量词 ∀ 或全局完备性谓词。 |
| 27 | **凡** | 6 / 6 / 0 / 0 | `C5_COMPOSE_MODAL` | `C5_FORALL: ∀ x : α, P x (unrestricted/typed universal binder)` | `FAN` | SPEC-V1 显式列出的一等全称量词“凡”，直接编译为全称量化绑定子 ∀。 |
| 28 | **则** | 0 / 34 / 0 / 0 | `C5_COMPOSE_MODAL` | `C5_IMPL: P → Q (conditional consequent; prose overload: contrastive topic particle)` | `ZE` | 双角色算子，在形式语义中主要承担条件蕴涵“若…则…”的推论箭头 →，篇章对比用法则保留为语境对比标记。 |
| 30 | **即** | 1 / 8 / 0 / 0 | `C5_COMPOSE_MODAL` | `C5_IFF_OR_EQ: P ↔ Q \| x = y (definitional identity / immediate implication; overload: copula)` | `JI` | 双角色重载算子，核心作用为形式等价 ↔、即时蕴涵或定义同一 =（如“闭即所闭”），语境强调句读时保留为聚焦标注。 |
| 31 | **可** | 22 / 22 / 0 / 4 | `C5_COMPOSE_MODAL` | `C5_POSSIBLE: ◇ P \| Decidable / Feasible / AG EF component` | `KE` | 高频可能性与可构造模态算子（衍生 22、定理 22），升级为 C5 可行性/可达性模态 ◇。 |
| 32 | **各** | 10 / 5 / 0 / 1 | `C5_COMPOSE_MODAL`, `S0_CARRIER` | `C5_EACH: ∀ i ∈ I, P (xᵢ) (component-wise distributive universal quantifier)` | — | 逐元分配全称量词，将全局断言按成员索引 i 拆分为各载体分量的全称约束 ∀ i。 |
| 34 | **唯** | 13 / 17 / 0 / 0 | `C5_COMPOSE_MODAL` | `C5_UNIQUE_ONLY: ∃! x, P x \| Q → P (uniqueness / necessary-condition quantifier)` | — | 唯一性与必要条件限定算子（定理出现 17 次），编译为唯一存在量词 ∃! 或反向必要条件约束。 |
| 45 | **得** | 13 / 6 / 0 / 0 | `C5_COMPOSE_MODAL`, `S1_DYNAMICS` | `C5_FEASIBLE_ATTAIN: ◇ P \| yields / attains target` | — | 高频可行与达成模态词（衍生定义 13 次），与“可/能”协同表达动力学演化可得证或可达之结果。 |
| 46 | **必** | 10 / 38 / 0 / 1 | `C5_COMPOSE_MODAL` | `C5_BOX: □_R P (dynamic necessity modality Box_R)` | — | SPEC-V1 核心必真模态组合子（定理出现 38 次），直接编译为关系必然算子 Box_R。 |
| 47 | **或** | 8 / 1 / 0 / 0 | `C5_COMPOSE_MODAL` | `C5_OR: P ∨ Q (logical disjunction / nondeterministic branch)` | `HUO` | SPEC-V1 显式列出的一等析取组合子 ∨，编译为命题析取或动力学非确定分支。 |
| 48 | **所** | 18 / 3 / 0 / 1 | `C1_PROJ`, `C2_CONDENSE` | `C1_PROJ: 所[R] = λ y. ∃ x, R x y (patient/target image; C2: 所闭[R])` | `SUO` | 核心端点投影组合子（衍生定义 18 次），提取关系 R 的受方像集并在“所闭”中构造传递可达闭包。 |
| 51 | **无** | 19 / 21 / 0 / 4 | `C5_COMPOSE_MODAL`, `S3_SCALE` | `C5_NOT_EXISTS: ¬ ∃ x, P x \| ∅ (overload: S3_SCALE zero '= 0')` | `WU` | 双角色强重载算子，逻辑上编码否定存在 ¬∃ 或空集 ∅（如无封、无合），量度上可消歧为零值 0。 |
| 56 | **有** | 40 / 19 / 0 / 2 | `C5_COMPOSE_MODAL`, `S3_SCALE` | `C5_EXISTS: ∃ x, P x (existential quantifier; overload: S3_SCALE > 0 / non-empty)` | `YOU` | SPEC-V1 显式列出的一等存在量词 ∃（衍生 40、定理 19），构作见证存在命题或非空正性约束。 |
| 58 | **每** | 6 / 5 / 0 / 3 | `C5_COMPOSE_MODAL`, `S4_CONTEXT` | `C5_EVERY_STEP: ∀ t, P t (stepwise/iterative universal quantifier)` | — | 逐轮/逐部全称量词（签名预览 3 次），编译为跨时间步或演化轮次的离散全称量化 ∀ t。 |
| 61 | **皆** | 11 / 4 / 0 / 1 | `C5_COMPOSE_MODAL` | `C5_ALL: ∀ x ∈ S, P x (collective universal quantifier)` | — | 集体全称量词“皆”，将主语群体上的性质统一编译为全称量化命题 ∀ x ∈ S, P x。 |
| 62 | **相** | 28 / 13 / 0 / 0 | `C5_COMPOSE_MODAL`, `C1_PROJ` | `C5_COUPLE_FEEDBACK: 相[R] (mutual / cyclic feedback coupling)` | — | SPEC-V1 显式列出的一等耦合组合子（衍生定义 28 次），直接构造双向交互与循环反馈算子 相[R]。 |
| 63 | **真** | 11 / 4 / 0 / 0 | `C5_COMPOSE_MODAL`, `S2_STRUCTURE` | `C5_VERITY: ⊤ / GroundTruth(P) (alethic truth vs apparent readout)` | — | 真值与底层真实性谓词（如真盲、真伪、真实），在编译中区分客观真值 ⊤ 与表层读数假象。 |
| 65 | **者** | 20 / 17 / 0 / 0 | `C1_PROJ`, `S2_STRUCTURE` | `C1_COMPREHENSION: 者[P] = {x // P x} (subtype / set comprehension)` | `ZHE` | SPEC-V1 显式列出的一等理解投影组合子（衍生 20、定理 17），把谓词 P 打包为子类型 {x // P x}。 |
| 66 | **而** | 145 / 40 / 0 / 1 | `C5_COMPOSE_MODAL` | `C5_SEQ_CONJ: 而[R, S] = R ; S \| P ∧ Q (sequential relational composition & conjunction)` | `ER` | 全库最高频黏连字（衍生 145、定理 40），升级为 C5_COMPOSE_MODAL 的顺序复合 R ; S 与合取主轴。 |
| 67 | **能** | 4 / 7 / 0 / 0 | `C1_PROJ`, `C5_COMPOSE_MODAL` | `C1_DOMAIN: 能[R] = λ x. ∃ y, R x y (agent/source projection & capability ◇)` | — | SPEC-V1 显式列出的一等投影组合子，提取关系 R 的施事定义域并兼具可行能力模态 ◇。 |
| 68 | **自** | 26 / 15 / 0 / 7 | `C1_PROJ`, `C4_REIFY`, `S4_CONTEXT` | `C1_DIAG: 自[R] = λ x. R x x (reflexive/diagonal; overload: Class_II ablative 'from')` | `ZI` | 核心双角色重载词（签名 7 次），在动力学与重入语境编译为一等对角组合子 自[R]，在处所语境消歧为起点介词。 |
| 70 | **若** | 0 / 11 / 0 / 0 | `C5_COMPOSE_MODAL` | `C5_IF: P → Q / Hyp P (conditional antecedent introducer)` | `RUO` | 条件前件引入组合子“若”（定理出现 11 次），按 PRC2 规范直接构作蕴涵前件或假设引入。 |
| 73 | **非** | 9 / 13 / 0 / 1 | `C5_COMPOSE_MODAL`, `S2_STRUCTURE` | `C5_COMPLEMENT: ¬ P x \| A \ B (type/predicate complement negation)` | `FEI` | SPEC-V1 显式列出的一等类/谓词补集否定算子，对结构属性或类型归属取补 ¬P。 |

### 第二类：指涉绑定与语境标记（`Class_II_BindingAndContext`）（共 10 字）

*属格回指（`之/其`）、起点/途径/终点格标（`从/由/以/至`）、处所与视角位标（`于/在/方`）、强重载施受定类标（`为`）。*

| # | 字 | 语料频次 (`def/thm/t40/sig`) | 目标域/组合子代数 | 形式签名 / 脱糖规则 | PRC2 `ParticleKind` | 归类依据与编译器处理 |
| ---: | :---: | :---: | :--- | :--- | :---: | :--- |
| 9 | **为** | 17 / 9 / 0 / 2 | `S4_CONTEXT`, `S2_STRUCTURE`, `C1_PROJ` | `RoleMarker: agent/benefactive/as-type (为 X 所 R; 以 X 为 Y; overload: copula = / :)` | — | 文言强重载词，主司施事/受事/定类绑定（如“以X为Y”“为X所R”），编译时须严格消歧为角色槽绑定或表层系词。 |
| 11 | **之** | 122 / 50 / 0 / 1 | `S0_CARRIER`, `S2_STRUCTURE`, `S4_CONTEXT` | `Binder/Genitive: field access x.f / application f x / anaphoric object` | `ZHI` | 核心属格与指涉绑定标记，将领属、定中修饰及宾语回指编译为字段投影、参数应用或语境变量引用。 |
| 13 | **于** | 42 / 29 / 0 / 1 | `S4_CONTEXT`, `S3_SCALE`, `S0_CARRIER` | `LocusMarker: locative/dative 'at/in/to' (overload: S3_SCALE comparator < / >)` | `YU` | 双角色重载域无关结构算子，主作 S4_CONTEXT 处所/对象格标记（于某境/于某态），遇程度谓词时消歧为 S3_SCALE 比较算子。 |
| 18 | **从** | 15 / 4 / 0 / 1 | `S0_CARRIER`, `S4_CONTEXT` | `SourceMarker: ablative origin 'from src' (RoleSlot.SRC)` | — | 离格起点标记，在迁移路径与切片构造中把前导项绑定为动力学起点 RoleSlot.SRC。 |
| 19 | **以** | 23 / 8 / 0 / 0 | `S4_CONTEXT`, `S1_DYNAMICS`, `S0_CARRIER` | `MeansMarker: instrumental/witness 'by/via x' (RoleSlot.MEANS; overload: purpose 'so that')` | `YI` | 工具与见证绑定核心标记，按 PRC2 槽位编译为 RoleSlot.MEANS 传参，并在目的从句中消歧为因果连接。 |
| 26 | **其** | 39 / 28 / 0 / 2 | `S0_CARRIER`, `S4_CONTEXT` | `Anaphora: bound variable / pronominal referent 'its / that'` | — | 第三人称与领属回指绑定词（衍生定义 39 次），在作用域内解析并绑定至最近的已引入载体变量。 |
| 36 | **在** | 15 / 3 / 0 / 3 | `S4_CONTEXT`, `S0_CARRIER` | `ContextLocus: situated 'at/in' ctx or set membership x ∈ S` | — | 内蕴处所与归属上下文标记（如“中界在粗细间”），将对象锚定于 S4_CONTEXT 局部视窗或 S2 集合区间。 |
| 50 | **方** | 8 / 8 / 0 / 0 | `S0_CARRIER`, `S4_CONTEXT` | `StandpointBinder: party/side role index (受方/施方; overload: temporal 'just then')` | — | 多义视角索引词，在认知语法中主作交互主体方（受方/施方）槽位绑定，遇副词义则消歧为时点标记。 |
| 60 | **由** | 47 / 8 / 0 / 0 | `S0_CARRIER`, `S1_DYNAMICS`, `S4_CONTEXT` | `SourceBinder: causal origin / parameterization 'from / induced by'` | — | 高频因果来源与参数化诱导标记（衍生定义 47 次），把前置因子绑定为当前结构的生成根源或纤维基底。 |
| 69 | **至** | 26 / 13 / 0 / 2 | `S0_CARRIER`, `S3_SCALE`, `S4_CONTEXT` | `DestBinder: RoleSlot.DST 'to/reaches' (overload: S3_SCALE bound 'at most/least')` | `ZHI_DST` | 终点到达槽位标记（PRC2 ZHI_DST，衍生定义 26 次），在迁移中绑定目的态 RoleSlot.DST，兼作尺度上下界界标。 |

### 第三类：数量、序阶与时态体貌（`Class_III_QuantityOrderTemporal`）（共 29 字）

*基数与重数（`一/二/两/三/四/六/单/多/众/仅`）、序阶尺度比较（`上/下/大/小/高/低/少/更/足`）、时序与体貌（`先/后/早/晚/已/未/仍/常/当/终`）。*

| # | 字 | 语料频次 (`def/thm/t40/sig`) | 目标域/组合子代数 | 形式签名 / 脱糖规则 | PRC2 `ParticleKind` | 归类依据与编译器处理 |
| ---: | :---: | :---: | :--- | :--- | :---: | :--- |
| 1 | **一** | 29 / 15 / 0 / 3 | `S3_SCALE`, `S0_CARRIER` | `Cardinal: 1 : Nat / Unit step or singleton unity` | — | 表示数量基数 1 或单步/统一单位，在编译器中降格为 S3_SCALE 常量 1 或单一载体计数。 |
| 2 | **三** | 1 / 3 / 0 / 1 | `S3_SCALE` | `Cardinal: 3 : Nat (Fin 3)` | — | 表示固定基数 3（如三限、三判），在编译器中降格为 S3_SCALE 离散常量 3。 |
| 3 | **上** | 17 / 6 / 0 / 1 | `S3_SCALE`, `S2_STRUCTURE` | `OrderBound: sup / ≥ / upward direction` | — | 表示序阶上界或向上方向（如上界、向上闭合），映射至 S3_SCALE 序结构与 S2_STRUCTURE 边界约束。 |
| 4 | **下** | 11 / 6 / 0 / 1 | `S3_SCALE`, `S2_STRUCTURE` | `OrderBound: inf / ≤ / downward direction` | — | 表示序阶下界或向下投影方向（如下底、向下），映射至 S3_SCALE 序下界与层次降维。 |
| 8 | **两** | 23 / 15 / 0 / 2 | `S3_SCALE`, `S0_CARRIER` | `Cardinal/Pair: 2 : Nat / Fin 2 (binary pairing)` | — | 表示成对基数 2（如两态、两通道），编译为 S3_SCALE 基数 2 或二元积索引 Fin 2。 |
| 12 | **二** | 4 / 13 / 0 / 2 | `S3_SCALE` | `Cardinal: 2 : Nat` | — | 表示纯数词基数 2（如二步），编译为 S3_SCALE 常量 2。 |
| 16 | **仅** | 1 / 3 / 0 / 0 | `S3_SCALE` | `Restrictor: cardinality/scope upper bound ≤ 1 / singleton` | — | 限制性数量/范围修饰词（仅此、仅局），在编译器中锚定 S3_SCALE 单例上界或局域范围限制。 |
| 17 | **仍** | 20 / 11 / 0 / 0 | `S4_CONTEXT`, `C2_CONDENSE` | `TemporalAspect: persistence across steps (holds_at t ∧ holds_at (t+k))` | — | 高频率时态持久体貌标记（衍生定义 20 次），表示经历转换后性质在 S4_CONTEXT 后继时刻依然保持。 |
| 20 | **众** | 10 / 4 / 0 / 0 | `S3_SCALE`, `S0_CARRIER` | `Plurality: finite ensemble / multi-agent family (\|I\| ≥ 2)` | — | 集合众数数量修饰词（众博、众网），锚定 S3_SCALE 多元索引集或群体载体簇。 |
| 21 | **低** | 1 / 0 / 0 / 0 | `S3_SCALE` | `ScaleOrder: low / < threshold (e.g. low rank)` | — | 序阶与度量极性词“低”，直接映射为 S3_SCALE 的低值端或严格小于比较约束。 |
| 23 | **先** | 33 / 16 / 0 / 0 | `S4_CONTEXT`, `S3_SCALE` | `TemporalOrder: prior / t₁ < t₂ (pre-condition phase)` | — | 时间先序标记（衍生定义 33 次），在 S4_CONTEXT 时间轴上显式约束事件或检查的前置时序。 |
| 25 | **六** | 0 / 1 / 0 / 0 | `S3_SCALE` | `Cardinal: 6 : Nat` | — | 表示固定基数 6，在编译器中降格为 S3_SCALE 自然数常量 6。 |
| 29 | **单** | 12 / 9 / 0 / 3 | `S3_SCALE`, `S0_CARRIER` | `Cardinal/Arity: 1 / unary / single-channel (Fin 1)` | — | 表示单元基数或一元性（单步、单裁），编译为 S3_SCALE 单位 1 或一维接口约束。 |
| 33 | **后** | 20 / 9 / 0 / 0 | `S4_CONTEXT`, `S3_SCALE` | `TemporalOrder: post / t₂ > t₁ (post-commit or post-exit horizon)` | — | 时间后序标记（如撤后自持、后续），在 S4_CONTEXT 中锚定切换、撤出或提交之后的视界阶段。 |
| 35 | **四** | 0 / 2 / 0 / 3 | `S3_SCALE` | `Cardinal: 4 : Nat (Fin 4)` | — | 表示固定基数 4（如四盲、四盾），在编译器中降格为 S3_SCALE 自然数常量 4。 |
| 37 | **多** | 37 / 10 / 0 / 0 | `S3_SCALE` | `Quantity/Degree: many / multi-step / > (n ≥ 2)` | — | 高频多数与多步量词（衍生定义 37 次），锚定 S3_SCALE 多元计数、多步迭代或大于比较。 |
| 38 | **大** | 14 / 8 / 0 / 0 | `S3_SCALE` | `ScaleOrder: large / > / macro-level` | — | 度量尺度与宏观量级修饰词，在 S3_SCALE 上编码严格大于比较或宏观尺度标识。 |
| 40 | **小** | 18 / 10 / 0 / 0 | `S3_SCALE` | `ScaleOrder: small / < / micro-level` | — | 度量尺度与微观量级修饰词，在 S3_SCALE 上编码小于比较或微观微扰边界。 |
| 41 | **少** | 5 / 0 / 0 / 1 | `S3_SCALE` | `ScaleOrder: few / less / < threshold` | — | 数量与幅度极性词“少”（如至少、少探），映射至 S3_SCALE 较小数额或下界比较。 |
| 42 | **已** | 2 / 2 / 0 / 0 | `S4_CONTEXT` | `TemporalAspect: perfective 'already committed' (≤ t)` | — | 完成体貌标记“已”，在 S4_CONTEXT 有限观测窗口内标记状态或偏差已经既成。 |
| 43 | **常** | 8 / 7 / 0 / 0 | `S4_CONTEXT`, `C5_COMPOSE_MODAL` | `TemporalFreq: always / invariant over time (∀ t, P t)` | — | 时间常驻频率标记（如常开、常控、常证），锚定 S4_CONTEXT 全时域不变性并与 C5 永真断言衔接。 |
| 44 | **当** | 0 / 4 / 0 / 0 | `S4_CONTEXT`, `C5_COMPOSE_MODAL` | `TemporalFrame: 'when / at time t' (contextual guard)` | — | 时间与条件语境帧标记（定理出现 4 次），标定当前态所处的观测时机并引出守卫条件。 |
| 53 | **早** | 1 / 3 / 0 / 0 | `S4_CONTEXT`, `S3_SCALE` | `TemporalOrder: early / τ < τ_crit` | — | 时间早晚比较词，在竞争时钟定理中显式编码检测与切换耗时严格早于崩溃上限的不等式。 |
| 54 | **晚** | 2 / 0 / 0 / 0 | `S4_CONTEXT`, `S3_SCALE` | `TemporalOrder: late / delayed (τ > τ_crit)` | — | 时间迟滞比较词（如晚滞、晚缓），锚定 S4_CONTEXT 中的滞后时延与 S3_SCALE 上界越限。 |
| 55 | **更** | 34 / 4 / 0 / 0 | `S3_SCALE` | `Comparative: strictly more / finer / further (x' > x)` | — | 高频比较级修饰符（衍生定义 34 次），在 S3_SCALE 序阶或精化关系上生成严格递增/更细比较。 |
| 57 | **未** | 7 / 11 / 0 / 2 | `S4_CONTEXT`, `C5_COMPOSE_MODAL` | `TemporalAspect: not yet within finite window (undecided / ¬ ∃ t ≤ T)` | — | 未然体貌与有限窗未决标记（如窗验不证全中的未决态），锚定 Firewall 1 有限前缀的悬置判定。 |
| 64 | **终** | 11 / 10 / 0 / 0 | `S4_CONTEXT`, `C2_CONDENSE` | `TemporalLimit: eventually / terminal horizon T (◇ / lim)` | — | 终极时态与渐近极限标记（衍生 11、定理 10），在 S4_CONTEXT 轨线上标定终态到达或长期归趋。 |
| 72 | **足** | 1 / 4 / 0 / 3 | `S3_SCALE` | `ScaleThreshold: sufficient / covers (threshold ≤ reserve)` | — | 充裕度与门槛覆盖量词（签名预览 3 次），直接编译为 S3_SCALE 上储量大于等于需求门槛的不等式。 |
| 74 | **高** | 8 / 4 / 0 / 0 | `S3_SCALE`, `C4_REIFY` | `ScaleOrder: high / > / higher-order rank (e.g. 高秩, 高元)` | — | 高阶与高量级修饰词（如高秩、高元），在 S3_SCALE 上编码高于比较，并在高阶结构中提示 C4 层级提升。 |

### 第四类：域无关篇章与体貌结构算子（`Class_IV_RhetoricalSurface`）（共 7 字）

*判断/承接/平行/推论/体貌/转折/让步与未测边界算子（`乃/亦/如/故/既/然/虽`）；全组在 `61` 条 `native_signature_preview_count` 有限样本中出现次数为 `0`（依 Rule 2 不视作死字或空填料）。*

| # | 字 | 语料频次 (`def/thm/t40/sig`) | 目标域/组合子代数 | 形式签名 / 结构定型 | PRC2 `ParticleKind` | 归类依据与编译器处理 |
| ---: | :---: | :---: | :--- | :--- | :---: | :--- |
| 10 | **乃** | 0 / 12 / 0 / 0 | `S2_STRUCTURE`, `S4_CONTEXT` | `StructuralRelator(copula_inference): definitional := / sequential consequent 'then' (S4_CONTEXT)` | — | 域无关判断与承接结构算子（“乃”），在定理推导中承担定义引入（`:=`）与顺承衔接，在规范认知 IR 中显式保留其关系/承接语义而非视作空填料。 |
| 15 | **亦** | 1 / 3 / 0 / 0 | `C5_COMPOSE_MODAL`, `S4_CONTEXT` | `StructuralRelator(parallel_conj): additive/parallel coupling 'also/likewise' (maps to ∧ / parallel branch in C5_COMPOSE_MODAL)` | — | 域无关平行并举结构算子（“亦”），编码命题间的平行合取 ∧ 或语境并列关联，在规范 IR 中保留为平行耦合而非直接擦除。 |
| 39 | **如** | 0 / 0 / 0 / 0 | `unmapped_yet` | `unmapped_yet (Rule 2): exemplification '例如' / structural likeness '如同' / conditional '若' (preserved un-erased)` | — | Rule 2 依然未知（`unmapped_yet`）算子：在 61 条原生签名样本中出现 0 次仅表示尚未测得，不得视作可擦除死字或空填料；显式保留于 `unmapped_yet`。 |
| 49 | **故** | 3 / 2 / 0 / 0 | `C5_COMPOSE_MODAL`, `S4_CONTEXT` | `StructuralRelator(discourse_inference): causal/deductive consequent 'therefore' (FW2-07 guarded in S1 vs S3)` | — | 域无关推论因果关系算子（“故”），在论证链与动力学推导中标记理由→结论的推论衔接（受 FW2-07 防火墙守卫，区分 S1 因果推演与 S3 规范动机），不在 IR 中抹除。 |
| 52 | **既** | 0 / 0 / 0 / 0 | `S4_CONTEXT`, `C5_COMPOSE_MODAL` | `StructuralRelator(FW1_aspect_premise): perfective/committed premise 'since / already' (S2/FW1 monitor stratum)` | — | 域无关已然体貌与前提算子（“既”），锚定 S4_CONTEXT 已承诺前提或 FW1 有限观测窗完成态（S2 监视层），在 61 条签名样本中 0 次出现属未测边界，不得视作空填料抹除。 |
| 59 | **然** | 0 / 10 / 0 / 0 | `C5_COMPOSE_MODAL`, `S4_CONTEXT` | `StructuralRelator(contrastive_state): adversative pivot 'however / thus' & state-predicate marker` | — | 域无关转折与状态关系算子（“然”），在推理与陈述中承担条件确认/转折枢纽（如“然而”“不然”）或状态标记（如“必然”“自然”），IR 中保留其转折与状态结构角色。 |
| 71 | **虽** | 10 / 6 / 0 / 0 | `C5_COMPOSE_MODAL` | `StructuralRelator(concession): concessive coupling 'although P, Q' (P ∧ Q with explicit contrastive/concessive scope in C5_COMPOSE_MODAL)` | — | 域无关让步转折算子（“虽”），在真值上归并入合取 P ∧ Q 的同时显式保留让步对比作用域标注，不作无标记丢弃。 |

## 3. 深度结构洞察与关键发现

### 3.1 最小认知组合子核：`所 / 能 / 相 / 自 / 者 / 而 / 合 / 非 / 必 / 凡 / 有`

在 Cognitive Grammar Spec v1 中，原本散落于「黏连结构算子」的一组高杠杆汉字实际上构成了无变量（point-free）或浅绑定的最小认知组合子内核。需要特别指出一个边界事实：**`合` 已经位于 `daoli-glyph-dag.json` 的 `roots`（`R1·关系与界隔`）中，并不在 `strict_glue` 74 字内**；其余十个核心算子（`所 / 能 / 相 / 自 / 者 / 而 / 非 / 必 / 凡 / 有`）则全部滞留在 `strict_glue` 中，亟待从「胶水」提升为 `Class_I_CognitiveCombinator` 一等公民：

1. **端点投影与结构打包核（`C1_PROJ`）**：`能[R] = λ x. ∃ y, R x y`（施事域投影）、`所[R] = λ y. ∃ x, R x y`（受事像投影，并在 `C2_CONDENSE` 中派生 `所闭[R]`）、`自[R] = λ x. R x x`（对角/自反限制，签名预览高达 7 次）、`者[P] = {x // P x}`（子类型理解打包）。这四者把日常汉语主谓宾名词化直接编译为关系演算切片。
2. **耦合与复合核（`C5_COMPOSE_MODAL` + `roots.合`）**：`而[R, S] = R ; S`（顺序复合与并发合取，全库 `derived=145, thm=40` 居首）与 `合`（交会积 / 并联复合）及 `相[R]`（互耦反馈循环，`derived=28, thm=13`）共同支撑开放系统的纵向与横向组合。
3. **布尔否定、模态与量词闭核（`C5_COMPOSE_MODAL`）**：`非`（类型/谓词补集否定）与 `必`（动力学必然模态 `Box_R`，`thm=38`）、`凡`（全称 `∀`）、`有`（存在 `∃`，`derived=40, thm=19`）补全了一阶关系模态基底，使系统无需引入任意深层 λ 绑定即可表达不动点核（`核`）、盲区驳斥（`界盲`）与开放未来（`AG EF`）。

### 3.2 文言双角色强重载字与严格槽位消歧：`为 / 以 / 自 / 于 / 则 / 即 / 无`

文言单字「一字多职」是直接把 `strict_glue` 当作平坦字符串表处理的致命瓶颈。以下七个高频核心字在 `daoli` 语料与文言句法中承担**跨类别双重角色**，编译器必须引入显式 `RoleSlot` / 句法框架消歧规则：

| 重载字 | 主导 IR 角色（默认归类） | 次生/重载角色 | 消歧判据与编译器槽位规则 |
| :---: | :--- | :--- | :--- |
| **为** | `Class_II`：施事/受事/定类绑定（`为 X 所 R`、`以 X 为 Y`） | `S1` 判断系词 `A = B` / `S3` `FW2-03` 规范目的（`为了/为@愿`） | 出现 `为…所…` 时绑定 `RoleSlot.AGENT`；出现 `以 A 为 B` 时解析为 `Binding(A : B)`；孤立 `NP₁ 为 NP₂` 保留为 `S1` 判断系词 `=`，遇规范目的语境（`为了/为@愿`）则隔离于 `S3` (`FW2-03`)。 |
| **以** | `Class_II`：工具/手段/见证格标（`PRC2 YI` → `RoleSlot.MEANS`） | `Class_I` / `S4`：目的连词（`以致/以保` → `→`）或 `以 A 为 B` 首标 | 紧接 `S0/S2` 论元且后随动词时绑定 `RoleSlot.MEANS`；句间领起结果从句时转为 `C5_IMPL` 或目的从句（受 `FW2-10` 边界检查）。 |
| **自** | `Class_I`：`C1_DIAG` 对角自反组合子 `自[R]`（`sig=7`） | `Class_II`：离格起点介词「从/由」（`自 x 至 y`） | 后接谓词/动词（`自证/自复/自协/自盲`）时编译为 `C1_PROJ: 自[R]`；与 `至` 成对或后接状态坐标时绑定 `RoleSlot.SRC`。 |
| **于** | `Class_II`：`S4_CONTEXT` 处所/对象格标（`PRC2 YU`，`at/in`） | `Class_III`：`S3_SCALE` 比较介词（`大于/小于/不低于`，如 `潜同于熵`） | 位于程度形容词或 `高/低/先/早/大/小` 之后时切换至 `S3_SCALE` 二元比较槽位 `LEFT/RIGHT`；否则归入 `S4_CONTEXT` 处所槽。 |
| **则** | `Class_I`：`C5_IMPL` 条件蕴涵推论算子 `P → Q`（`PRC2 ZE`，`thm=34`） | `Class_IV`：对比话题结构算子（「至于…则…」） | 前有 `若/凡/当` 或连接两个命题子句时编译为 `P → Q`；单置于名词主语后作话题对比停顿时保留为语境对比标记。 |
| **即** | `Class_I`：`C5_IFF_OR_EQ` 定义同一/双向蕴涵 `↔ / =`（如 `闭即所闭`） | `Class_IV`：即时副词/聚焦判断算子（「就是/立即」） | 连接两结构式或两命题（`X 即 Y`）时编译为定义等价 `=` 或 `↔`；修饰动作谓词（`即转`）时保留为时序/聚焦算子。 |
| **无** | `Class_I`：`C5_NOT_EXISTS` 否定存在 `¬∃` / 空集 `∅`（`PRC2 WU`，`sig=4`） | `Class_III`：`S3_SCALE` 零值谓词 `= 0`（如 `无失/无误`） | 后接性质/约束/结构名词（`无封/无合/无全序`）时编译为 `¬∃` 或 `∅`；后接 `S3` 可加量词（`耗/失/熵/误`）时允许绑定至 `q = 0`。 |

*补充重载提醒*：**`与`**（`C5` 并列合取 `∧`/`×` vs `Class_II` 伴随格标 `with`）、**`方`**（`Class_II` 主体视角 `受方/施方` vs `Class_III` 时点「方才」）、**`至`**（`Class_II` 终点 `RoleSlot.DST` vs `Class_III` 极值界 `至多/至少`）亦需在词法后阶段做上下文配对消歧。

### 3.3 域无关篇章与体貌结构算子：`乃 / 亦 / 然 / 虽 / 故 / 既 / 如`（及 `且` 的句法重载）

在 `61` 条定理的原生签名预览样本中，**`乃 / 亦 / 然 / 虽 / 故 / 既 / 如`** 七字的频次为 **`0`**（`sig = 0`）。依 `AGENTS.md` Rule 2 与 `CROSS-SESSION-HANDOFF.md` 的认识论校正：**有限样本 `0` 命中绝不意味着「空词」「死字」或可无损擦除的填料**，而是表明其承担的是篇章推论、体貌、让步或尚待映射的域无关结构算子角色，编译器应显式定型并保留其信息：

- **显式结构关系定型（Preserved Structural Relators）**：
  - **`乃`**：判断/顺承关系算子（`S2_STRUCTURE, S4_CONTEXT`，`derived=0, thm=12`），保留定义引入（`:=`）与序列承接（`then`）语义。
  - **`亦`**：平行并举算子（`C5_COMPOSE_MODAL, S4_CONTEXT`，`derived=1, thm=3`），映射为命题间的平行合取 `∧` 或语境并列关联。
  - **`故`**：篇章推论因果算子（`C5_COMPOSE_MODAL, S4_CONTEXT`，`derived=3, thm=2`），记录理由→结论推导衔接，并受 `FW2-07` 防火墙约束（区分 `S1` 因果与 `S3` 规范理由）。
  - **`既`**：已然体貌与前提引入算子（`S4_CONTEXT, C5_COMPOSE_MODAL`，`0/0/0/0`），在 `S2 / FW1` 监视层中标定已承诺前提或有限窗完成态。
  - **`然`**：转折枢纽与状态关系算子（`C5_COMPOSE_MODAL, S4_CONTEXT`，`derived=0, thm=10`），保留转折对比（`然而/不然`）与状态标记（`必然/自然`）语义。
  - **`虽`**：让步转折算子（`C5_COMPOSE_MODAL`，`derived=10, thm=6`），真值上归并入合取 `P ∧ Q` 的同时保留让步对比作用域标注。
- **`unmapped_yet` 诚实保留（Rule 2）**：`如`（`0/0/0/0`）在例如（`例如`）、结构比况（`如同`）与假设（`如果`）中活跃使用，依 Rule 2 显式保留于 `unmapped_yet`（依然未知），禁止作死字抹除。
- **关于 `且` 的双层界分**：在 `SPEC-V1-SCHEMA.json` 的 `C5_COMPOSE_MODAL` 与 `PRC2` 的 `ParticleKind.QIE` 中，`且` 是严格的一等逻辑合取算子 `∧`（`derived=11, thm=7, sig=3`，如 `四盲合一`、`逾步必逸`）；当其作篇章递进连接（「姑且/而且」）时，显式标为语境递进关系算子（`discourse_relator`），而非丢弃语义。

### 3.4 对 `daoli-glyph-dag`、`PRC2` 与 `CGG1` 的落地建议

1. **对 `daoli-glyph-dag.json`（词典层升级）**：
   - 废除平坦的单一字符串 `strict_glue` 分类方式，将 `strict_glue` 拆分为 `combinator_core`（28 字，直接挂载 `C1..C5` 签名）、`binding_context`（10 字）、`scale_order_temporal`（29 字）与 `discourse_and_aspect_relators`（7 字，含 `unmapped_yet` `如`）。
   - 为双角色重载字（`为/以/自/于/则/即/无/与/方/至`）在 DAG 中增加 `disambiguation_rule` 字段，禁止无上下文的静态单义映射。
2. **对 `PRC2`（`guarded_alignment/zh_grammar.py` 解析器升级）**：
   - 当前 `ParticleKind` 已覆盖 20/74 个 `strict_glue` 字（`BU, YU_WITH, QIE, ZHI, YU, YI, FAN, ZE, JI, KE, HUO, SUO, WU, YOU, ZHE, ER, ZI, ZHI_DST, RUO, FEI`），但尚缺 `Class_I` 中极高频的 **`能`（`C1` 域投影）、`相`（`C5` 互耦）、`互`、`全`（`sig=7`）、`各`、`每`、`皆`、`唯`、`得`、`真`、`假`**，以及 `Class_II` 中的 **`为`、`其`（`derived=39`）、`从`、`由`（`derived=47`）、`在`、`方`**。建议在下一版 `ParticleKind` 中优先补齐这批高频缺口。
   - 针对 `ParticleKind.BI_HE` 等既有复合粒子，建议保留「单字 `BI`（`必` → `□_R`）+ 复合 `BI_HE`（`必合`）」两级匹配，避免复合词吞并单字模态。
   - 利用 `RoleSlot`（如 `SRC/DST/MEANS/CTX/SCALE`）显式落地第 3.2 节的 7 字消歧表，使 `于` 在 `RoleSlot.SCALE` 与 `RoleSlot.CTX` 间可静态类型检查。
3. **对 `CGG1`（Lean 4 形式化层与组合子语法对接）**：
   - 在 Lean 语法宏与前端解析中，优先将 **`所 / 能 / 自 / 者 / 而 / 相 / 非 / 必 / 凡 / 有` + `roots.合`** 锁定为 11 字核心原语表，对应验证 `C1_PROJ`、`C2_CONDENSE` 与 `C5_COMPOSE_MODAL` 的全部定理签名；`Class_IV` 七字作为篇章/体貌/让步结构算子与 `unmapped_yet` 在前端与 IR 元数据中显式保留，不作静默擦除。
   - 对 `Class_III` 中的 `仍 / 未 / 常 / 先 / 后 / 早 / 晚 / 足`，在对接 `S3_SCALE` 与 `S4_CONTEXT` 时强制要求显式附着窗口参数 `T` 或储耗阈值 `R`，守住 Firewall 1（有限窗未决 `未` 永不外推为 `常`）的静态边界。
