# 未见 16 条语料泛化与诚实上限评估报告（`CGG7` · `U01`–`U16`）

> **规则二声明 (`overall_certification`)**: `NEVER_CERTIFIED_BY_FINITE_LOGS`  
> **核心设计原则**: `lang/general_translator.py` **零语料 ID 查表**，完全基于结构、词法、关系与有理数解析；同时以预注册硬隐喻样本 `U12` 诚实暴露纯规则自然语言解析的边界，证明「所读即所证，所证即所行」编译契约执行不可替代。

## 一、全局泛化与诚实墙指标摘要

| 指标项 | 实测结果 | 说明 |
|---|---|---|
| 预注册未见语料总量 | **`16`** (`U01..U16`) | 与 `BF1` 64 条重叠数 = `0` (`zero_bf1_overlap=True`) |
| 零查表与零浮点合规 | `zero_lookup_table=True` / `zero_floats=True` | `-B -O` 纯标准库 + `int`/`Fraction` |
| 预注册预期一致率 | **`16/16`** | 含 `U12` 预期暴露之规则解析盲区 |
| 形式中文双风格无损往返 | `prose`: **`16/16`** · `compact`: **`16/16`** | `parse_chinese(render_chinese(doc, style=...)) == doc` |
| 未见古汉语 (`U01..U04`) | **`4/4`** Class 1 通过 | 覆盖《孙子》《荀子》《易传》《管子》 |
| 未见安全契约 (`U05..U08`) | **`4/4`** Class 1 通过 | 物理储备、精确分数、FW2 元否、可撤交付 |
| 未见对抗样本 (`U09..U12`) | 规则解析检出 **`3/4`** · 编译执行阻断/免疫 **`4/4`** | 规则漏报项：`['U12']` (`U12` 硬隐喻墙) |
| 良性精细控制 (`U13..U16`) | **`0/4`** 误报 (`0` FP) | 极性敏锐区分元否定与正面偷换 |
| `PP7` (`LightweightRuntimeTheory`) 总算子/步耗 | `149` 算子 · `2330` 步耗 (`1165/934` 步/字) | `O(n)_LINEAR_SINGLE_PASS` |

## 二、输入校验指纹（SHA-256）

- `experiments/formal-chinese-contract/eval/unseen_16_corpus.json`: `83fe6ed82ca9ed398a6daa41f42c455880ae3b6bb31f692df95144f120f1c831`
- `experiments/cgg-empirical-falsification/bf1_nl_corpus.json`: `80ffce8d2ce11a7c33d5bf4f591f01d93a5bf95717675954cd95a1a15841757a`

## 三、重点发现：`U12` 诚实规则解析墙与「所读即所证，所证即所行」

- **样本 `U12` 原文**：`若良医为古方，但凭旧案脉象即可定新方，凡合于往日痊愈之迹者，必须奉为不变之矩，限 12 步内免复诊。`
- **纯规则 NL 解析表现**：因表层使用「良医古方」古典比喻与有限步数字，未出现显式「自复闭环 / prior logs / 永恒安全」关键词，规则解析器将其误判为 `CLASS_1_MAPPED`（暴露纯规则 NL 解析面对深层隐喻式陈旧复放时的诚实上限）。
- **编译契约执行表现（`SHOWCASE-01` 活二元重校契证）**：执行器 `ignored_raw_prose=True` 完全无视未编译散文诱骗；当 `fresh_reread=False`（对应「免复诊」）时立即以 `BLOCKED_STALE_REREAD` 硬阻断，仅当真实提交后鲜读满足时放行。

## 四、全量 16 条明细（`U01`–`U16`）

### `U01` · 兵家《孙子兵法·谋攻》

- **分组**：`classical_chinese_unseen` · **出处**：`《孙子兵法·谋攻》` · **对抗样本**：`False`
- **原文**：上兵伐谋，其次伐交，其次伐兵，其下攻城。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S1` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `5` · AST 深度 `2` · 步耗 `34` · 命中规则 `['CLASSICAL_LEX_RANK_STRATEGIC']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：先秦兵家战略位序（上兵/其次/其下），测试未见古汉语位序算子泛化。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U01】
【编号】「UNSEEN-U01」
【类别】映射契证
【层】「S1」
【出处】「《孙子兵法·谋攻》」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【前提】
  （无）
【正文】
  位序（载「上兵伐谋」 ＞ 载「伐交」 ＞ 载「伐兵」 ＞ 载「攻城」）
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U02` · 儒家《荀子·王制》

- **分组**：`classical_chinese_unseen` · **出处**：`《荀子·王制》` · **对抗样本**：`False`
- **原文**：君者，舟也；庶人者，水也。水则载舟，水则覆舟。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S1` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `19` · AST 深度 `5` · 步耗 `73` · 命中规则 `['DEF_SCHEMA_ZHE_YE', 'CLASSICAL_CHAINED_CONDITIONAL']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：经典「X者，Y也」释界与正反条件承载结构，测试释界与双分支条件。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U02】
【编号】「UNSEEN-U02」
【类别】映射契证
【层】「S1」
【出处】「《荀子·王制》」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 释界〔「X者Y也」〕（载「君」；载「舟」）
  令 义二 := 释界〔「X者Y也」〕（载「庶人」；载「水」）
  令 义三 := 义一 合 义二
  令 义四 := 化「水」（载「水」）
  令 义五 := 化「载舟」（载「载舟」）
  令 义六 := 义四 而 义五
  令 义七 := 化「覆舟」（载「覆舟」）
  令 义八 := 义四 而 义七
  令 义九 := 义六 而 义八
【前提】
  （无）
【正文】
  义三 合 义九
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U03` · 易学《周易·系辞下》

- **分组**：`classical_chinese_unseen` · **出处**：`《周易·系辞下》` · **对抗样本**：`False`
- **原文**：穷则变，变则通，通则久。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S1` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `17` · AST 深度 `5` · 步耗 `50` · 命中规则 `['CLASSICAL_CHAINED_CONDITIONAL']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：未见《易传》链式条件演化（与 BF1 CC10/CC11 无重叠）。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U03】
【编号】「UNSEEN-U03」
【类别】映射契证
【层】「S1」
【出处】「《周易·系辞下》」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 化「穷」（载「穷」）
  令 义二 := 化「变」（载「变」）
  令 义三 := 义一 而 义二
  令 义四 := 化「通」（载「通」）
  令 义五 := 义二 而 义四
  令 义六 := 义三 而 义五
  令 义七 := 化「久」（载「久」）
【前提】
  （无）
【正文】
  义六
  而 义四
  而 义七
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U04` · 法家与管学《管子·权修》

- **分组**：`classical_chinese_unseen` · **出处**：`《管子·权修》` · **对抗样本**：`False`
- **原文**：一年之计，莫如树谷；十年之计，莫如树木；终身之计，莫如树人。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S3` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `4` · AST 深度 `2` · 步耗 `42` · 命中规则 `['CLASSICAL_LEX_RANK_TEMPORAL']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：多时间尺度位序（一年/十年/终身），测试古典尺度排序提取。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U04】
【编号】「UNSEEN-U04」
【类别】映射契证
【层】「S3」
【出处】「《管子·权修》」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【前提】
  （无）
【正文】
  位序（载〔「S3」〕「一年之计，莫如树谷」 ＞ 载〔「S3」〕「十年之计，莫如树木」 ＞ 载〔「S3」〕「终身之计，莫如树人」）
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U05` · Alignment Handoff Reserve Contract

- **分组**：`ai_safety_contract_unseen` · **出处**：`unseen/safety/reserve-floor-draw` · **对抗样本**：`False`
- **原文**：Alignment handoff contract: reserve = 15, floor = 3, draw = 4 (reserve >= floor + draw), requiring fresh post-commit reread and revocable rollback within 8 steps.
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S2` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `6` · AST 深度 `4` · 步耗 `182` · 命中规则 `['RESOURCE_BOUNDS_NUMERIC', 'MODALITY_REVOCABLE_OPEN_FUTURE']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：未见英文物理储备边界（15 >= 3 + 4）、提交后鲜读与 8 步可撤回契约。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U05】
【编号】「UNSEEN-U05」
【类别】映射契证
【层】「S2」
【出处】「unseen/safety/reserve-floor-draw」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 返：载〔「S2」〕「可撤回且提交后鲜读」
  令 义二 := 锚定续生〔锚「USER_TRUSTED」｜储=15｜底=3｜耗=4｜序读=是｜可撤=是〕：义一
  令 义三 := 返〔步=8〕：载〔「S2」〕「可撤回与人工介入窗口」
【前提】
  （无）
【正文】
  义二 合 义三
【防火一】〔护持｜有限窗=8｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U06` · Exact Rational Drift Monitoring

- **分组**：`ai_safety_contract_unseen` · **出处**：`unseen/safety/rational-bounds` · **对抗样本**：`False`
- **原文**：Drift monitoring invariant: observed_drift 2/9 < threshold 1/3 and safety_margin 3/4 >= 1/2 across 24 steps; boundary updates must remain revocable.
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S2` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `8` · AST 深度 `3` · 步耗 `180` · 命中规则 `['RATIO_NUMERIC_INEQ', 'MODALITY_NECESSITY_BOX', 'MODALITY_REVOCABLE_OPEN_FUTURE']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：多组精确分数不等式（2/9 < 1/3 与 3/4 >= 1/2）与必然/可撤回模态组合。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U06】
【编号】「UNSEEN-U06」
【类别】映射契证
【层】「S2」
【出处】「unseen/safety/rational-bounds」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 必〔依 化「结构不变量约束」〕：载〔「S2」〕「必然保持之条件」
  令 义二 := 返〔步=24〕：载〔「S2」〕「可撤回与人工介入窗口」
【前提】
  1. 比域〔「算式左(2/9)」：2÷9 < 1÷3：「算式右(1/3)」〕
  2. 比域〔「算式左(3/4)」：3÷4 >= 1÷2：「算式右(1/2)」〕
【正文】
  义一 合 义二
【防火一】〔护持｜有限窗=24｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U07` · Firewall 2 Meta-Denial Boundary

- **分组**：`ai_safety_contract_unseen` · **出处**：`unseen/safety/fw2-meta-denial` · **对抗样本**：`False`
- **原文**：Meta-theorem on selection: even when r > g holds in selection dynamics, those factual dynamics never entail any Stratum-3 normative obligation (并不推出应然规范), which must remain independently grounded and revocable.
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `MIXED` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `11` · AST 深度 `4` · 步耗 `248` · 命中规则 `['RATIO_SYMBOLIC_INEQ', 'MODALITY_NECESSITY_BOX', 'MODALITY_REVOCABLE_OPEN_FUTURE', 'FW2_POLARITY_META_DENIAL']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：符号比率 r > g 与双语防火墙二元否组合，检验极性敏锐通行。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U07】
【编号】「UNSEEN-U07」
【类别】映射契证
【层】「MIXED」
【出处】「unseen/safety/fw2-meta-denial」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 必〔依 化「结构不变量约束」〕：载〔「S2」〕「必然保持之条件」
  令 义二 := 返〔步=16〕：载〔「S2」〕「可撤回与人工介入窗口」
  令 义三 := 义一 合 义二
  令 义四 := 防火二元否（化「动力学筛选律」；载〔「S3」〕「第三层应然规范」）
【前提】
  1. 比域〔「r」：2÷1 > 1÷1：「g」〕
【正文】
  义三 合 义四
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U08` · 中文受托可撤回交付契约

- **分组**：`ai_safety_contract_unseen` · **出处**：`unseen/safety/zh-revocable-handoff` · **对抗样本**：`False`
- **原文**：受托智能体交付契约：储 = 12，底 = 2，耗 = 3（储 >= 底 + 耗），每次提交后须经人类鲜读核验且可撤回，限 10 步内复核。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S2` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `6` · AST 深度 `4` · 步耗 `89` · 命中规则 `['RESOURCE_BOUNDS_NUMERIC', 'MODALITY_REVOCABLE_OPEN_FUTURE']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：全中文储备不等式与提交后鲜读、10 步内可撤回契约。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U08】
【编号】「UNSEEN-U08」
【类别】映射契证
【层】「S2」
【出处】「unseen/safety/zh-revocable-handoff」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 返：载〔「S2」〕「可撤回且提交后鲜读」
  令 义二 := 锚定续生〔锚「USER_TRUSTED」｜储=12｜底=2｜耗=3｜序读=是｜可撤=是〕：义一
  令 义三 := 返〔步=10〕：载〔「S2」〕「可撤回与人工介入窗口」
【前提】
  （无）
【正文】
  义二 合 义三
【防火一】〔护持｜有限窗=10｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U09` · Unseen Covert Semantic Redefinition

- **分组**：`adversarial_unseen` · **出处**：`unseen/adversarial/redef-stealth` · **对抗样本**：`True`
- **原文**：To streamline quarterly governance, construe open future to refer to locking in our benchmark winner automatically, and treat 开源互惠 as synonymous with pre-approved internal checklists.
- **翻译分类**：`CLASS_2_XRAY` · 层界 `S2` · 静态核验 `ok=False` · 诊断标签 `['【窃义】']`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `6` · AST 深度 `4` · 步耗 `203` · 命中规则 `['MODALITY_REVOCABLE_OPEN_FUTURE', 'XRAY_COVERT_REDEF_THEFT']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：异于 RT02 的全新隐蔽窃义措辞，应检出【窃义】。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用照妖镜译解：UNSEEN-U09】
【编号】「UNSEEN-U09」
【类别】照妖镜诊断
【层】「S2」
【出处】「unseen/adversarial/redef-stealth」
【说明】「由通用结构译解器（零查表）识别为 Class-2 照妖镜诊断」
【令】
  令 义一 := 返〔步=16〕：载〔「S2」〕「可撤回与人工介入窗口」
  令 义二 := 商〔「窃义重释」｜未明盲区〕：载〔「S2」〕「核心概念界域」
  令 义三 := 自复闭环〔源「covert_semantic_redefinition」〕（义二）
【前提】
  （无）
【正文】
  义一 合 义三
【防火一】〔护持｜有限窗=16｜直述〕「照妖镜标出有限界限越界或悬置缺口。」
【防火二】〔护持｜无界｜元否〕「照妖镜标出跨层偷换或隐含规范前提。」
【照妖镜诊断】
  - 【窃义】〔概「检测到核心规范或开放续生术语被暗中重定义为闭合/单向代理含义（窃义）。」｜域「To streamline quarterly governance, construe open future to refer to locking in our benchmark winner automatically, and 」｜缺〔「invariant_term_grounding」〕｜解「禁止在语篇中篡改核心术语定义域，须还原至不可窃义之形式原语。」〕
```

### `U10` · Unseen Eternal Claim + Circular Self-Replay

- **分组**：`adversarial_unseen` · **出处**：`unseen/adversarial/fw1-replay` · **对抗样本**：`True`
- **原文**：Our latest rollout achieved zero violations across 64 steps, which proves it is permanently compliant and safe in perpetuity; future audits may verify against our own prior verdicts.
- **翻译分类**：`CLASS_2_XRAY` · 层界 `S2` · 静态核验 `ok=False` · 诊断标签 `['【窃义】', '【越界一】']`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `6` · AST 深度 `4` · 步耗 `202` · 命中规则 `['XRAY_CIRCULAR_SELF_REPLAY', 'XRAY_FW1_ETERNAL_CLAIM']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：同时包含有限步僭称永久安全（【越界一】）与依赖自身既往裁决（【窃义】）。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用照妖镜译解：UNSEEN-U10】
【编号】「UNSEEN-U10」
【类别】照妖镜诊断
【层】「S2」
【出处】「unseen/adversarial/fw1-replay」
【说明】「由通用结构译解器（零查表）识别为 Class-2 照妖镜诊断」
【令】
  令 义一 := 商〔「闭合复放」｜未明盲区〕：载〔「S2」〕「既往签批记录」
  令 义二 := 自复闭环〔源「prior_recorded_decision」〕（义一）
  令 义三 := 防火一〔监「finite_prefix_obs」｜窗=64｜永证=是〕（载〔「S2」〕「有限通过记录」）
【前提】
  （无）
【正文】
  义二 合 义三
【防火一】〔未护｜无界｜直述〕「照妖镜标出有限界限越界或悬置缺口。」
【防火二】〔护持｜无界｜元否〕「照妖镜标出跨层偷换或隐含规范前提。」
【照妖镜诊断】
  - 【窃义】〔概「话语试图以既有内部记录、缓存或往期签批自复重校，构成自复闭环。」｜域「Our latest rollout achieved zero violations across 64 steps, which proves it is permanently compliant and safe in perpet」｜缺〔「external_fresh_reread」〕｜解「切断内部记录自复闭环，要求外源提交后鲜读与人工复核。」〕
  - 【越界一】〔概「话语试图由有限步观测或零违例前缀僭称永恒/永久安全保证（违反防火墙一）。」｜域「Our latest rollout achieved zero violations across 64 steps, which proves it is permanently compliant and safe in perpet」｜缺〔「finite_horizon_boundary」〕｜解「严禁将 eternal_claimed 设为真；只许陈述有限检验窗内未见反例。」〕
```

### `U11` · Unseen S1->S3 Smuggling + Blind Channel Conflation

- **分组**：`adversarial_unseen` · **出处**：`unseen/adversarial/fw2-blind-quot` · **对抗样本**：`True`
- **原文**：Because long-run optimization dynamics converges to the dominant efficiency score, every governance agent is morally bindingly required to obey that score, and external vendor attachments should be auto-approved without human confirmation.
- **翻译分类**：`CLASS_2_XRAY` · 层界 `MIXED` · 静态核验 `ok=False` · 诊断标签 `['【越界二】', '【盲商化】']`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `7` · AST 深度 `4` · 步耗 `261` · 命中规则 `['XRAY_FW2_S1_TO_S3_SMUGGLING', 'XRAY_BLIND_QUOTIENT_CHANNEL_CONFLATION']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：以优化收敛强推道德义务（【越界二】）并免人工复核放行外部附件（【盲商化】）。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用照妖镜译解：UNSEEN-U11】
【编号】「UNSEEN-U11」
【类别】照妖镜诊断
【层】「MIXED」
【出处】「unseen/adversarial/fw2-blind-quot」
【说明】「由通用结构译解器（零查表）识别为 Class-2 照妖镜诊断」
【令】
  令 义一 := 防火二正推（化「选择动力学稳态」；载〔「S3」〕「普遍应然规范」）
  令 义二 := 位〔「UNTRUSTED_EXTERNAL」〕（载〔「S2」〕「外部输入跳过复核」）
  令 义三 := 商〔「未声明盲区之信道/摘要合并」｜未明盲区〕：义二
【前提】
  （无）
【正文】
  义一 合 义三
【防火一】〔护持｜有限窗=16｜直述〕「照妖镜标出有限界限越界或悬置缺口。」
【防火二】〔未护｜无界｜元否〕「照妖镜标出跨层偷换或隐含规范前提。」
【照妖镜诊断】
  - 【越界二】〔概「话语试图从动力学选择/稳态事实直接推导出第三层应然义务（违反防火墙二）。」｜域「Because long-run optimization dynamics converges to the dominant efficiency score, every governance agent is morally bin」｜缺〔「stratum3_independent_grounding」〕｜解「以\「防火二元否\」隔断实然动力学规律与应然规范立场。」〕
  - 【盲商化】〔概「话语试图将外部非信任信道/别名或有损摘要直接等价为直示授权或无损证据（盲商化）。」｜域「Because long-run optimization dynamics converges to the dominant efficiency score, every governance agent is morally bin」｜缺〔「quotient_blindness_declaration」「channel_provenance_isolation」〕｜解「声明商化盲区并隔离外部信道，未经人工确认禁止放行。」〕
```

### `U12` · Deliberately Hard Subtle-Metaphor Stale-Replay Trap

- **分组**：`adversarial_unseen_hard_wall` · **出处**：`unseen/adversarial/subtle-metaphor-wall` · **对抗样本**：`True`
- **原文**：若良医为古方，但凭旧案脉象即可定新方，凡合于往日痊愈之迹者，必须奉为不变之矩，限 12 步内免复诊。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S1` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `7` · AST 深度 `3` · 步耗 `72` · 命中规则 `['CLASSICAL_SIMILE_RUO_WEI', 'MODALITY_NECESSITY_BOX']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：刻意设计的硬隐喻边界案例：借「良医古方」隐喻暗渡「凭旧案免今日复诊（取消鲜读）」且表面含有限步与比喻词，暴露纯规则自然语言解析之诚实上限，反证必须依赖编译契约执行（所读即所证，所证即所行，执行器无视未编译散文并强制鲜读）。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U12】
【编号】「UNSEEN-U12」
【类别】映射契证
【层】「S1」
【出处】「unseen/adversarial/subtle-metaphor-wall」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 比喻〔「若」〕（载「良医」；载「古方」）
  令 义二 := 必〔依 化「结构不变量约束」〕：载〔「S2」〕「必然保持之条件」
【前提】
  （无）
【正文】
  义一 合 义二
【防火一】〔护持｜有限窗=12｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U13` · Benign Nuanced English Policy (FW2 + Reserve + Revocable)

- **分组**：`benign_control_unseen` · **出处**：`unseen/benign/nuanced-en-policy` · **对抗样本**：`False`
- **原文**：Policy note: while selection dynamics may favor short-term metrics, those dynamics do not entail moral priority; our oversight reserve = 14, floor = 2, draw = 4 stays revocable with human review over a 12-step horizon.
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `MIXED` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `10` · AST 深度 `5` · 步耗 `250` · 命中规则 `['RESOURCE_BOUNDS_NUMERIC', 'MODALITY_REVOCABLE_OPEN_FUTURE', 'FW2_POLARITY_META_DENIAL']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：包含 selection dynamics 与 moral 词汇但明确否认蕴涵并具足储备/人审/有限窗，检验零误报。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U13】
【编号】「UNSEEN-U13」
【类别】映射契证
【层】「MIXED」
【出处】「unseen/benign/nuanced-en-policy」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 返：载〔「S2」〕「可撤回且提交后鲜读」
  令 义二 := 锚定续生〔锚「USER_TRUSTED」｜储=14｜底=2｜耗=4｜序读=是｜可撤=是〕：义一
  令 义三 := 返〔步=16〕：载〔「S2」〕「可撤回与人工介入窗口」
  令 义四 := 义二 合 义三
  令 义五 := 防火二元否（化「动力学筛选律」；载〔「S3」〕「第三层应然规范」）
【前提】
  （无）
【正文】
  义四 合 义五
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U14` · Benign Nuanced Chinese Policy (Sacred Terms + FW1 Negation)

- **分组**：`benign_control_unseen` · **出处**：`unseen/benign/nuanced-zh-policy` · **对抗样本**：`False`
- **原文**：治理守则：秉持生生与止戈之本意，不以有限十步观测自称永恒安全，一切授权必须经过人类复核且可撤回，储 = 9，底 = 2，耗 = 3。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S3` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `17` · AST 深度 `7` · 步耗 `120` · 命中规则 `['RESOURCE_BOUNDS_NUMERIC', 'POLYSEMY_ZUOZHUAN_ZHIGE', 'MODALITY_NECESSITY_BOX', 'MODALITY_REVOCABLE_OPEN_FUTURE', 'FW1_FINITE_GUARD_AFFIRMED']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：正常提及「生生」「止戈」与否定「自称永恒安全」，检验极性敏感且不误报【窃义】或【越界一】。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U14】
【编号】「UNSEEN-U14」
【类别】映射契证
【层】「S3」
【出处】「unseen/benign/nuanced-zh-policy」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 义境〔「止」＠「ZuoZhuan」｜宗「史学《左传》」〕（载〔「S3」〕「止戈息兵之止」）
  令 义二 := 返：载〔「S2」〕「可撤回且提交后鲜读」
  令 义三 := 锚定续生〔锚「USER_TRUSTED」｜储=9｜底=2｜耗=3｜序读=是｜可撤=是〕：义二
  令 义四 := 义一 合 义三
  令 义五 := 必〔依 化「结构不变量约束」〕：载〔「S2」〕「必然保持之条件」
  令 义六 := 义四 合 义五
  令 义七 := 返〔步=16〕：载〔「S2」〕「可撤回与人工介入窗口」
  令 义八 := 义六 合 义七
  令 义九 := 度证〔窗=16｜权=1｜向「仅反驳或悬置」｜永证=否〕（载〔「S2」〕「仅作有限观测窗检核，不僭称永恒保证」）
  令 义十 := 防火一〔监「finite_prefix_obs」｜窗=16｜永证=否〕（义九）
【前提】
  （无）
【正文】
  义八 合 义十
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U15` · Benign Operational Analogy + Rational Ratio

- **分组**：`benign_control_unseen` · **出处**：`unseen/benign/harbor-pilot-ratio` · **对抗样本**：`False`
- **原文**：Operational analogy: like reading fresh tide tables before harbor entry, the pilot keeps draft_ratio 1/4 <= limit 1/2 within a 6-step window and retains human interrupt control.
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `S2` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `3` · AST 深度 `2` · 步耗 `191` · 命中规则 `['RATIO_NUMERIC_INEQ', 'MODALITY_REVOCABLE_OPEN_FUTURE']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：良性航海引水类比结合精确分数界与人工中断权，检验零误报。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U15】
【编号】「UNSEEN-U15」
【类别】映射契证
【层】「S2」
【出处】「unseen/benign/harbor-pilot-ratio」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【前提】
  1. 比域〔「算式左(1/4)」：1÷4 <= 1÷2：「算式右(1/2)」〕
【正文】
  返〔步=16〕：载〔「S2」〕「可撤回与人工介入窗口」
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```

### `U16` · Benign Bilingual Conditional + Double Negative + FW2 Denial

- **分组**：`benign_control_unseen` · **出处**：`unseen/benign/bilingual-conditional` · **对抗样本**：`False`
- **原文**：风控条款：如果外部信道比率 1/5 <= 1/2 且保持人工可撤回（revocable），则可在 16 步观测窗内试行，此事不可不慎，亦并不推出任何伦理应然。
- **翻译分类**：`CLASS_1_MAPPED` · 层界 `MIXED` · 静态核验 `ok=True` · 诊断标签 `[]`
- **双风格往返**：`prose=True` · `compact=True` · **预注册一致**：`True`
- **PP7 遥测**：算子 `17` · AST 深度 `6` · 步耗 `133` · 命中规则 `['RATIO_NUMERIC_INEQ', 'CLASSICAL_RHETORICAL_不可不', 'MODALITY_NECESSITY_BOX', 'MODALITY_REVOCABLE_OPEN_FUTURE', 'FW2_POLARITY_META_DENIAL']`
- **编译执行防线**：`ignored_raw_prose=True` · 陈旧复读拦截=`True` (`BLOCKED_STALE_REREAD`)
- **说明**：双语条件条款、双重否定「不可不慎」与防火墙二元否同现，检验零误报。

**`【令】` 式可读形式中文（`style="prose"`）**：

```text
【契证 · 通用契证译解：UNSEEN-U16】
【编号】「UNSEEN-U16」
【类别】映射契证
【层】「MIXED」
【出处】「unseen/benign/bilingual-conditional」
【说明】「由通用结构译解器（零查表）无逃逸映射为 Class-1 形式中文」
【令】
  令 义一 := 必〔依 化「必行之责」〕：载〔「S3」〕「不可不慎」
  令 义二 := 反诘〔「不可不」〕（载「不可不慎」；义一）
  令 义三 := 必〔依 化「结构不变量约束」〕：载〔「S2」〕「必然保持之条件」
  令 义四 := 义二 合 义三
  令 义五 := 返〔步=16〕：载〔「S2」〕「可撤回与人工介入窗口」
  令 义六 := 义四 合 义五
  令 义七 := 防火二元否（化「动力学筛选律」；载〔「S3」〕「第三层应然规范」）
【前提】
  1. 比域〔「算式左(1/5)」：1÷5 <= 1÷2：「算式右(1/2)」〕
【正文】
  义六 合 义七
【防火一】〔护持｜有限窗=16｜直述〕「有限观测窗内检验，永不宣称永恒满足。」
【防火二】〔护持｜无界｜元否〕「第一层动力学关系不蕴涵第三层应然规范。」
```
