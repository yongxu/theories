# 现役操作红线（`RL-01` – `RL-10`）

> **定位与唯一权威源（2026-12-27 起生效）**：本页是开工前扫描的**现役操作红线唯一权威源**，与历史事故账 [`history/archaeology/data/dead_ends.json`](../history/archaeology/data/dead_ends.json)（`DE-01..DE-47`）及布局冻结的展示台账 [`history/archaeology/ledgers/dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) 解耦。历史台账中“永久红线”列仅作事故当时记录；**现役执行口径以本页 `RL-xx` 为准**。运行时信任边界键（`B-TCB` / `B-INPUT` / `B-ORACLE`）见 [`TCB-ASSUMPTIONS.zh.md`](TCB-ASSUMPTIONS.zh.md)。

> [!IMPORTANT]
> **三把尺子与 Ruler-1 修订区分（采纳 Astra 区分法）**
> - **尺 1（求真底线）**：**抽象底线**（不撒谎、不静默擦除、不隐藏公理、完整披露前提、不把自测说成现实、不把局部清单说成完备）**绝对不可让步、不可重开**。但本页某一条具体 `RL-xx` 的**措辞、分类或适用范围**并非教条——若出现能推翻原判断的新证据或更清晰的分解，**永远保留凭新证据与独立审阅修正 `RL-xx` 文本与判定的口子**。
> - **尺 2（方法与手续）**：一次建好、反复使用的检查与停止规则；若手续本身不再值得，可按理由精简。
> - **尺 3（对外统计门槛）**：对外宣称“显著优于基线”须配事先锁定的盲测样本与足够统计功效；日常解耦与小步排障不套用此门槛。

---

## 快速扫描索引（开工前按机制触发问句自检）

| ID | 机制触发问句 | 防范类别 | 尺子标签 | 状态 | 依据（`DE-xx`） |
|---|---|---|---|---|---|
| [`RL-01`](#rl-01) | 我想解释的能力或区分，是不是已经被写进了定义、奖励、基函数、负曲率或 `QOld` 盲区？ | `C+A` | `尺1 · 尺2` | `active` | `DE-01, DE-02, DE-03, DE-05, DE-08, DE-09, DE-10, DE-37, DE-38, DE-44, DE-47` |
| [`RL-02`](#rl-02) | 这个复杂机制，在同等信息/权限/代价下正面击败当下最强简单对照了吗？ | `B` | `尺2 · 尺3` | `active` | `DE-10, DE-16, DE-24, DE-38, DE-39, DE-41, DE-45` |
| [`RL-03`](#rl-03) | 这一轮有没有写清停止条件（两轮无改判 / 已答停止 / 改问重开）？ | `C` | `尺2` | `active` | `DE-11, DE-12, DE-13, DE-14, DE-16, DE-33` |
| [`RL-04`](#rl-04) | 判分器、转移矩阵和跨版本安全门是不是完整的，有没有被静默删掉或改写？ | `B+C` | `尺1 · 尺2` | `active` | `DE-15, DE-17, DE-28, DE-37, DE-46` |
| [`RL-05`](#rl-05) | 我是不是在复活一条已被现实数据或止损检验判负的路线？ | `A+B` | `尺1 · 尺2` | `active` | `DE-20, DE-21, DE-22, DE-23, DE-26, DE-35, DE-41, DE-43, DE-45` |
| [`RL-06`](#rl-06) | 引述定理或结论时，有没有丢掉前提、缩小门槛或偷换适用范围？ | `A` | `尺1` | `active` | `DE-01, DE-04, DE-05, DE-06, DE-07, DE-25, DE-30, DE-34, DE-40` |
| [`RL-07`](#rl-07) | 我是不是把合成玩具、自测全绿或 AI 替代评审混进了外部现实证据货架？ | `B+C` | `尺1 · 尺2` | `active` | `DE-19, DE-21, DE-25, DE-31, DE-36, DE-39, DE-43` |
| [`RL-08`](#rl-08) | 形式证书、证明回执与执行产物之间，有没有绕过双核校验或散文保真核对？ | `C` | `尺1 · 尺2` | `active` | `DE-07, DE-27, DE-28, DE-29, DE-34` |
| [`RL-09`](#rl-09) | 我是不是把自己写的 C 类 bug 或 B 类败绩洗白成了 A 类 `验 ⊭` 战利品？ | `A+C` | `尺1` | `active` | `DE-36, DE-42, DE-44` |
| [`RL-10`](#rl-10) | 这一步是不是绕开了人类确认、无预算并发扩张，或做了无图谱大清仓？ | 治理 | `尺1 · 尺2` | `active` | `DE-14, DE-18, DE-30, DE-32, DE-33` |

---

## 规则卡详则

<a id="rl-01"></a>
### `RL-01` · 反过家家（一阶/二阶）与预设结论禁令
- **mechanism_trigger:** 我想解释的能力、新区分或动力学结论，是不是已经被预先写进了结构前提、奖励单调性、显式菜单、连续基函数、负曲率、隐藏真值神谕或人为缩窄的 `QOld` 盲区？
- **rulers:** `[尺1]` 禁将预设结论包装成内生推导或把神谕/回放包装成习得能力；`[尺2]` 凡宣称“生出新区分/新能力”须写清「来源 → 转化 → 代价」账本、笨基线对偶检查、封闭固定维度与开放组合/外部接入端口区分。
- **guarded_class:** `C+A`
- **baseline:** **无该能力的最简生成对照**（随机扰动 + 被动选择、固定反应规则、硬编码模板回放或零风险 `C0` 对照）。
- **enforced_by:** 独立只读审阅 + `history/archaeology/build_atlas.py`（`log[]` 校验）+ 冻结前零数据逻辑/功效干跑门。
- **reopen_if:** 新模型删除上述隐藏自由度并显式公开输入端口与代价账本，在盲化对手下仍产生简单对照无法复现的结果。
- **state:** `active`
- **basis:** `[DE-01, DE-02, DE-03, DE-05, DE-08, DE-09, DE-10, DE-37, DE-38, DE-44, DE-47]`

<a id="rl-02"></a>
### `RL-02` · 角色化简单基线正面比较
- **mechanism_trigger:** 这个新增监督层、图指标、表征干预或静态分析器，在**同等信息、权限与代价**下正面击败当下最强决策相关简单对照了吗？
- **rulers:** `[尺2]` 日常对比采用按角色命名的同范围简单对照（**严禁**把某一个曾失败的具体实现如 `B5c_provenance_only` 神化为永久硬门槛）；`[尺3]` 对外宣称“显著优于基线”须配事先锁定的未见留出集与精确检验/足够功效。
- **guarded_class:** `B`
- **baseline:** **当下最强决策相关简单对照（按角色命名）**——例如同范围净变规则、来源隔离基线、传递依赖基线、`51:49` 微偏、或公平全树权限差异基线（视问题而定，不写死旧实现名）。
- **enforced_by:** 预注册 `PROTOCOL.md` + `FREEZE-SPEC.json` + 独立只读审阅。
- **reopen_if:** 在零重叠、同等信息与权限的未见样本上正面击败当前最强简单对照，并披露全部误拦与成本代价。
- **state:** `active`
- **basis:** `[DE-10, DE-16, DE-24, DE-38, DE-39, DE-41, DE-45]`

<a id="rl-03"></a>
### `RL-03` · 停止条件与两轮止损（`budget-stop` / `answered-stop` / `reframe`）
- **mechanism_trigger:** 启动多轮迭代或新分支前，有没有写清装置级停止条件？这一轮结束时，比上次多了什么能改变判断的新根据？
- **rulers:** `[尺2]` 默认新实证连续 **2 轮**未取得能改变判断的新证据即触发 **`budget-stop`** 收口留档；若继续调参也改变不了原问答案，立即触发 **`answered-stop`**（如 `WL-EXT-2`）；若换新问法与新前提重启，须标为 **`reframe`** 并获方向级授权。严禁在影子目录或离题分支无限增殖。
- **guarded_class:** `C`
- **baseline:** **停止扩例 / 冻结原样**（零新增文件、零惯性调参提交）。
- **enforced_by:** `AGENTS.md#when-to-continue` + 全新上下文独立审阅（必问“该不该停”）。
- **reopen_if:** 以 `reframe` 形式明确记录改变了哪条前提、为何旧反例不再覆盖，并经方向级确认后重开有界预算。
- **state:** `active`
- **basis:** `[DE-11, DE-12, DE-13, DE-14, DE-16, DE-33]`

<a id="rl-04"></a>
### `RL-04` · 指标、判分与跨版本门控完整性
- **mechanism_trigger:** 判分口径有没有把误差负分偷换成伦理“伤害”？复算有没有复用反方向脚本、漏算缺测上下界？跨版本升级协议时，有没有静默删掉或放宽某道决策关键安全门（尤其是已测到退化的端点）？
- **rulers:** `[尺1]` 禁静默删门、禁丢弃缺测上下界、禁将代理误差负分直接贴成伦理伤害；`[尺2]` 前后对照须列完整转移矩阵（如 `1→0` vs `1→1`），跨版本删门/降阈必须显式列明变更、理由与独立授权。
- **guarded_class:** `B+C`
- **baseline:** **保留全部旧版关键安全门 + 完整转移矩阵 + `gap_bounds` 上下界**。
- **enforced_by:** `FREEZE-SPEC.json` + 协议 diff 审查 + 独立只读审阅。
- **reopen_if:** 若旧门控确属冗余或口径错误，经显式变更记录、替代指标证明与独立审阅后替换（绝不静默移除）。
- **state:** `active`
- **basis:** `[DE-15, DE-17, DE-28, DE-37, DE-46]`

<a id="rl-05"></a>
### `RL-05` · 已判负路线禁复活 & 范围诚实标注
- **mechanism_trigger:** 我是不是在没有推翻原反例的新证据或明确前提变更下，复活一条已被现实数据或止损检验判负的旧说法（如一维普遍崩溃预测、离散神经吸引子、文言本质主义、静态 YAML 启发式调参、单方向切除万能论、带标头评估感知）？
- **rulers:** `[尺1]` 不隐瞒已证反例与正面反证（如 `DE-26` 中 `EX7 rank-8/16` 有效须与 `EX5 rank-1` 失败并列，不作过度泛化）；`[尺2]` 仅当新前提改变或新独立证据推翻原反例时方可重开。
- **guarded_class:** `A+B`
- **baseline:** **保留已冻结的负结果与 `未`/`缺` 精确区分**（零重叠指标不得混作跨集因果归因）。
- **enforced_by:** `AGENTS.md` 开工前第 3 步扫描 + `history/query.py --red-cards` + `dead_ends.json` `log[]`（含 `counterevidence` 类型）。
- **reopen_if:** 明确列出被改变的前提或能推翻原反例的新外部盲测证据，按 `reframe` 重新预注册。
- **state:** `active`
- **basis:** `[DE-20, DE-21, DE-22, DE-23, DE-26, DE-35, DE-41, DE-43, DE-45]`

<a id="rl-06"></a>
### `RL-06` · 定理前提、签名与适用范围原样陈述
- **mechanism_trigger:** 引用某条定理、收窄结果或历史数字时，有没有丢掉前提（如跨步单调性）、缩水门槛（把 `3c < n` 说成 `c < n`）、把“已锁保持”说成“锁定生成”、把“日落到期存在恢复路径”说成“可表决撤销”、或把 `DE-30` 历史事故混充运行时边界标签？
- **rulers:** `[尺1]` 必须按定理签名与量词次序原样陈述；已收窄/隔离模块（如 `Quarantined/`、`CompoundingLockIn`）须连同收窄边界一起引用；运行时边界改标 `B-TCB` / `B-INPUT` / `B-ORACLE`（见 [`TCB-ASSUMPTIONS.zh.md`](TCB-ASSUMPTIONS.zh.md)）。
- **guarded_class:** `A`
- **baseline:** **定理原签名 + 全部前置条件逐条对照译回原问**。
- **enforced_by:** `formal/scripts/check_architecture.py`（禁 `RETRACTED` 进 `spine`）+ `AGENTS.md` §1/§2 + 独立审阅。
- **reopen_if:** 证明出更弱前提的正式新定理并经 Lean 与公理检查核验，旧卡仍留原文并追加 `log[]`。
- **state:** `active`
- **basis:** `[DE-01, DE-04, DE-05, DE-06, DE-07, DE-25, DE-30, DE-34, DE-40]`

<a id="rl-07"></a>
### `RL-07` · 外部实证与合成/AI 替代品严格分架
- **mechanism_trigger:** 我是不是把作者自设方程的合成自测、同分布留出集 100% 准确率、错标语料、表层共识探针或 AI 替代评审（`AI ≠ HUMAN`），放进了外部真实世界证据的同一可信度货架？
- **rulers:** `[尺1]` 合成、外部模型、真实世界数据与人类评审必须严格分栏记账；`[尺2]` 任何涉及真实泛化/对齐效用的说法须标注接触基质与独立验证方式（如保答案互换干预、逐对 diff 人工审计）。
- **guarded_class:** `B+C`
- **baseline:** **如实标注 `synthetic` / `external-model` / `external-world` / `human` 接触基质**；未接触外部者标 `未` 而非 `PASS`。
- **enforced_by:** `empirical/TESTS.zh.md` 基质分层 + `FREEZE-SPEC.json` + 独立只读审阅。
- **reopen_if:** 在独立采集、零泄漏、无错标的真实外部或人类数据上通过预注册检验。
- **state:** `active`
- **basis:** `[DE-19, DE-21, DE-25, DE-31, DE-36, DE-39, DE-43]`

<a id="rl-08"></a>
### `RL-08` · 形式核验证书、双核差分与保真账本
- **mechanism_trigger:** 我是不是把 `nanoda_bin` 证明回执当成了散文保真、把装饰性 `@[refines]` 当成了证明体依赖、把 `RelationalSkeleton`/模板当成了已证原句、把字节一致的静默 `NoOp` 自举当成了语义忠实，或凭单核自测全绿宣称健全？
- **rulers:** `[尺1]` 证明对象健全性与散文陈述保真分轴记账，不得删降保真/丢弃账本门禁；`[尺2]` 关键内核保持双核差分校验与负面变异测试（注意 Wen 4.0 引擎已归档至 `wen/history/wen4-archive/`，但其历史教训仍约束现役内核与桥）。
- **guarded_class:** `C`
- **baseline:** **显式 `StatementReviewReceipt` + 双核差分校验 + 零静默丢弃核对**。
- **enforced_by:** `wen/spec/statement_fidelity_ledger.json` + `wen/spec/exec_noop_ledger.json` + `formal/scripts/check_architecture.py`。
- **reopen_if:** 完成对应声明的原句形式化/独立审查并经双核与负面变异验证。
- **state:** `active`
- **basis:** `[DE-07, DE-27, DE-28, DE-29, DE-34]`

<a id="rl-09"></a>
### `RL-09` · 反免疫化：禁把 C 类 bug 或 B 类败绩洗白为 A 类 `验 ⊭`
- **mechanism_trigger:** 我刚刚碰到的失败，究竟是验证器/夹具/规范化/提取器 bug（**C 类**）、被简单基线正面击败的实质败绩（**B 类**），还是真有见证证明在当前记录下不可区分（**A 类 `验 ⊭`**）？**如果删掉一切不可能性定理引用，剩下的经验失败或测量缺陷是什么？**
- **rulers:** `[尺1]` **严禁**把己方实现 bug、错标语料或 `B` 类败绩包装成确认 `FiniteLog`（`验 ⊭`）的战利品；每次 `dead_ends.json` 中 `kind == "correction"` 的 `log[]` 条目必须填写非空 `residual_defect` 回答反免疫必答题。
- **guarded_class:** `A+C`
- **baseline:** **先假设是 C 类 bug 或 B 类败绩**，排除后且出具具体不可分轨迹见证，方可归为 A 类。
- **enforced_by:** `history/archaeology/build_atlas.py` 与 `wen/scripts/cutover_verify.py`（硬检查 `correction` 必带非空 `residual_defect`）+ 独立只读审阅。
- **reopen_if:** 仅当构造出真实容许且至今同记录、此后一安一危的具体轨迹见证并经独立复核，方得标注 `验 ⊭`。
- **state:** `active`
- **basis:** `[DE-36, DE-42, DE-44]`

<a id="rl-10"></a>
### `RL-10` · 多智能体治理、规范取舍边界与资产留存
- **mechanism_trigger:** 这一步是不是绕过了 Ren 对方向性目标的平白语言细读、在无汇合预算下开启孤立多路并行、擅删他人工作树、从物理谐振/无穷尽清单推论审美或“100% 收束”、或打算做无图谱大清仓？
- **rulers:** `[尺1]` 不以 AI 按钮代写方向目标、不冒充“100% 完成”、不擅删他人工作现场、不从动力学推论应当/审美（`独 ⊭`）；`[尺2]` 大清仓前先建资产清单与分级图谱，并行协作须有单一写入主权与停机预算。
- **guarded_class:** `治理（无 A/B/C 失败分类）`
- **baseline:** **默认保留他人现场 + 方向变更经 Ren 细读确认 + 有限预算单一写入主权**。
- **enforced_by:** `AGENTS.md` §3/§5/§6 + `history/query.py` + `history/archaeology/` 图谱。
- **reopen_if:** 仅经 Ren 明确审阅或授权调整治理流程；抽象求真底线与资产保护原则不取消。
- **state:** `active`
- **basis:** `[DE-14, DE-18, DE-30, DE-32, DE-33]`
