# T1-16 外部回顾性冻结预注册实证与 Gate 0 协议（`T16-PLATFORM-RETURN-V1`）

- **协议编号：** `T16-PLATFORM-RETURN-V1`（目录 `empirical/external/t16-platform-return-v1/`）
- **登记性质（对齐 [`dep-cut-resilience-v1/FREEZE-SPEC.json`](../dep-cut-resilience-v1/FREEZE-SPEC.json#L15)）：** **`pre-analysis registration on retrospective public data (not prospective)`**——本协议为**「回顾性冻结预注册对照」**，**非真正的前瞻性双盲实验**（因 `2018–2024` 公开平台事件结局已在现实世界公开）。真正无先验知情的前瞻性确证严格留待未来实时前瞻登记研究（§5.3）。
- **证据层级（`mirror/empirical_status.py` `VALID_STANDINGS`）：** 严格 **`external-world`**（零合成数据、零作者自造语料混入留出计分，严守 [`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)）
- **对齐的现役标杆与红牌底线：**
  - 现役标杆：[`Q4-COMPOUNDING-LOCKIN-V1`](../../agents/q4-compounding-lockin-v1/RESULTS.md)（[`PROTOCOL.md`](../../agents/q4-compounding-lockin-v1/PROTOCOL.md)、[`FREEZE-SPEC.json`](../../agents/q4-compounding-lockin-v1/FREEZE-SPEC.json)）、[`Q5-BR-1`](../../human/q5-bearer-return-v1/RESULTS.md)（[`PROTOCOL.md`](../../human/q5-bearer-return-v1/PROTOCOL.md)、[`FREEZE-SPEC.json`](../../human/q5-bearer-return-v1/FREEZE-SPEC.json)）、[`L5-OSS-COMMIT-SPLIT-V4`](../../agents/l5-oss-commit-split-v4/RESULTS.md)（Gate 0 `SUPPLY_LIMITED` 硬停机范式）、[`MIND-GENESIS.zh.md#L226-L248`](../../../docs/design/MIND-GENESIS.zh.md#L226-L248)（Cheng 迎合实验 & [坎帕拉公开报告删留重放](../../human/kampala-reports/README.zh.md)）、[`LIVING-INQUIRY-WHOLE-PICTURE.zh.md` §6](../../../docs/design/LIVING-INQUIRY-WHOLE-PICTURE.zh.md#L135-L157)
  - 永久红牌禁区：[`DE-20..DE-26`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L121-L134)（禁一维标量普遍预测、禁未胜简单基线宣称有效）、[`DE-31`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L145)（禁内外混架）、[`DE-34..DE-39`](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L158-L167)（禁误报通胀、禁事后错标、禁缺行未报上下界、禁弱靶子）
- **两道永久防火墙（零公理形式锚点）：**
  1. **`NEVER_CERTIFIED_BY_FINITE_LOGS`（`验 ⊭`）：** [`FiniteLog.splitPassesBad`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L99-L105) 与 [`exactRange`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L146)——局部平台指标前缀良好，**永不证明**生态或承受者底座未受损。
  2. **`NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`（`独 ⊭`）：** [`Boundaries.ParamIndep.notEntails`](../../../formal/Dao/Core/Kernel/Boundaries.lean#L163-L171)——即便观测到某类规则收紧动力学，动力学本身逻辑上**推不出**「收费/改规必然不正当」或「某方必须免费维护」；规范评价须由显式价值承诺（[`THEWAY.md`](../../../THEWAY.md)）独立承担。

---

## 0. 核心科学问题、预测力 vs 因果识别边界与已撤回弱靶子

归档研究 `archive/v1-final:_process/research/2026-10-05-generative-foundation-review/foundation-assessment/MARKET-INTERNET-DEGENERATION.md`（以下简称 `MID-2026-10`）在 §§3、9 已根据 Ren 的外部性纠正**正式撤回**过弱的靶子（「平台营收增长与第三方路径关闭并存」不足以构成新理论检验，因为传统外部性已充分解释），并在 §§50–52（L723–L744）标出了两项尚未闭合的缺口：(i) 真实过渡承担与旧承诺成本，(ii) 下游适应/退出如何反馈至平台规则维持与再修改的**返回方向**。

### 0.1 本协议真正检验什么，以及**绝对不能**宣称什么（预测关联 vs 因果闭环严格分离）

> **待检验的主预测假说（事前底座结构预测力假说 `H_RP_PRED`）：**
> 在商业平台／开源基础设施于时刻 $t_0$ 发起**首轮收紧型**规则／API／抽成／许可／治理冲击后，**事前底座与制衡结构**（迁移导出成本、独立可运行替代与分发通道、非可撤回制衡信道）能否在**样本外回顾性冻结对照**中预测 $(t_0, t_0 + 730\text{d}]$ 的**二次政策走向**（继续收紧 / 维持 / 实质回调或绑定开放），并在全集及可事前辨认的分歧子集上正面击败常规市场势力+财务压力（`R1`）、早期补贴退坡/基建成本回收（`R2`）、路径替代（`R3`）及零特征简单基线（`always-HOLD` / 多数类 / 冲击类型）？

> **强制因果边界声明（防止越界归因）：**
> 1. **`T1`/`T2`（`S_recourse → R_e`）检验的是事前结构特征对二次政策走向的样本外预测关联，并不等价于完成「递归返回路径因果闭环」的因果识别！**
> 2. 即使 `T1`/`T2` 全面获胜，也**不能排除独立外生监管或公共标准压力同时驱动高事前制衡（`B3a = 1`）与事后政策回调（`R_e = -1`）**的混杂路径；**严禁**将 `T1`/`T2` 胜出宣称为「已证伪外生解释」或「已证明内生递归反馈闭环」。
> 3. 任何试图向因果返回路径推进的证据必须单列于上游决策信道账本 **`C4_return_channel_evidence`**（§2.3）；缺乏直接上游因果信道记录的机制环节一律按 [`AGENTS.md`](../../../AGENTS.md) §2 显式记为 **`unmapped_yet`**。

本协议同步冻结两项辅助结构检验（与 `Q5` 及 [`MIND-GENESIS.zh.md#L226-L248`](../../../docs/design/MIND-GENESIS.zh.md#L226-L248) 精确对齐）：
- **`H_PB`（`A5` 商空间局部监控器盲区 / `验 ⊭`）：** 在无自由参数的固定布尔商规则 `A5_local_health_pass` 下，存在多个经独立审计且留一法稳健的事件对，其**早于二次政策分岔**的局部营收与活跃度前缀在容差内接近且双双通过 `A5`，随后却在 24 个月终点分岔为「实质回调/开放（`R_e = -1`）」与「继续收紧（`R_e = +1`）」，直接实例化 [`FiniteLog.splitPassesBad`](../../../formal/Dao/Core/Kernel/FiniteLog.lean#L99-L105) 于 **`A5` 商空间监控器**（明确区分「商空间精确相等」与「原始连续前缀精确相等」）。
- **`H_SC`（异议者差异流失 / `Y_t = X_t D_t`）：** 仿照[坎帕拉删留重放](../../human/kampala-reports/README.zh.md#L32)与 Cheng 迎合实验（[`MIND-GENESIS.zh.md#L228-L236`](../../../docs/design/MIND-GENESIS.zh.md#L228-L236)），在满足事前队列遥测下限且未提前回调的事件上，严格早于首次回调前发表公开异议的参与者较非异议者是否呈现更高的后续退出率（$\Delta_{\text{sel}}(e) > 0$）。

---

## 1. 严格样本外确定性抽样框与去污染规则

为杜绝事后选样偏差（`MID-2026-10` §7「不满意者选样」对手）与标签污染（`DE-36`），本协议**严禁**从任何「enshittification 盘点清单」、媒体批评合集、博客回顾或作者记忆中抽取事件。所有样本外事件必须由**唯一、确定性、锁定于 `<= 2017-12-31` 历史快照**的公共名录机械枚举。

### 1.1 观测窗口与零右删失规则
- **主窗口（首次收紧型规则变更公告日 $t_0$）：** `2018-01-01` 至 `2024-06-30`（UTC）。
- **无右删失保证：** 截至 `2026-07-01`（及以后任意执行日），每个入组事件均拥有完整且未截断的 **24 个月（`730` 天）后续观察期** $(t_0, t_0 + 730\text{d}]$（对齐 `Q5` Leg B 剔除未满随访期截断偏差的纪律）。

### 1.2 三层唯一确定性公共名录规则（全部锁定于 `<= 2017-12-31` 历史快照）
各层仅采用**唯一确定性名录合集规则**，先固定名录快照 URL 与 Wayback/GitHub 时间戳（全部 `<= 2017-12-31`）再扫描 `[2018-01-01, 2024-06-30]` 公告；若同一实体同时命中多层，按确定性优先级 **`S2 > S3 > S1`** 唯一归属一层，避免重叠计件：

| 抽样层 | 唯一确定性事前实体名录规则（严格锁定 `<= 2017-12-31` 快照） | 机械抓取入口（公开、有日期戳、可 SHA-256 存档） | 结局自然双向覆盖说明 |
|---|---|---|---|
| **S1 · 开发者 API / 云 / SaaS / 游戏引擎与社交平台** | 取两个 `<= 2017-12-31` 公开快照的确定性并集：(a) **Stack Overflow 2017 Developer Survey**（归档日 `<= 2017-12-31`）中排名前 `20` 的单一商业运营平台/数据库/引擎（须在 2017 年已提供公开第三方 API/SDK/插件市场）$\cup$ (b) **2017 财年 SEC 10-K/20-F** 营收排名前 `20` 且在 2017 财报中披露公开第三方开发者 API/生态市场的上市软件/互联网平台；按法定实体 ID 去重后取唯一确定集合 | 官方 Developer Changelog / Blog RSS 历史存档（Wayback Machine CDX API）、SEC EDGAR 10-K/8-K 条款变更披露 | 涵盖 API 收费加码、运行费撤回/改写、速率限制回调、条款维持 |
| **S2 · 开源双许可 / Open-Core 基础设施项目** | **GH Archive / GitHub 截至 `2017-12-31T23:59:59Z`** 满足以下全部条件的唯一确定仓库集：(a) `stargazers_count >= 5,000`；(b) 截至 `2017-12-31` 根目录 `LICENSE*`/`COPYING*` 为 OSI 认证开源许可；(c) 仓库由单一商业实体作为主要版权/维护方运营 | GitHub REST/GraphQL API 扫描 `[2018-01-01, 2024-06-30]` 对根目录 `LICENSE*`/`COPYING*` 的收紧型变更提交（commit diff）+ OSI 官方通告存档 | 天然捕获「OSI→SSPL/BSL/专有后继续收紧」、「维持」及「24m 内撤回/重返 OSI/捐献基金会」 |
| **S3 · 应用商店 / 创作者与双边数字交易市场** | 截至 `2017-12-31` 公开财报或年度行业报告中按 **2017 年度 GMV/营收**排名的全球前 `15` 家数字应用商店、创作者订阅平台与双边数字市场（锁定快照 URL + SHA-256 后方启动扫描） | 官方开发者政策更新存档、监管立案前原始官方政策公告（**严格仅按 $t_0$ 首次收紧公告入组，不论后续回调或维持**） | 涵盖抽成加码、迫于互操作/抗议回调佣金、维持费率 |

### 1.3 客观入组触发器（`T0_TIGHTENING_SHOCK`，严格仅限**收紧型** $t_0$ 初始公告）
为消除「初始开放型冲击导致 `R_e = -1`（回调）与 `R_e = +1`（收紧）语义反转」的方向混淆，本协议主样本**严格仅纳入首轮收紧型／限制型／提价型 $t_0$ 冲击**（纯自发无前序收紧的初始开放公告单列于独立描述日志 `exogenous_opening_log.json`，不混入主样本）。

上述确定性名录中的任意一次官方一手公告（或根目录 `LICENSE*` 变更提交），**当且仅当**其 $t_0$ 时刻的**初始公告文本／提交 diff 本身**满足以下 5 项**收紧型**结构触发器之一（绝不查看严格晚于 $t_0$ 的任何反应、抗议或回调），即机械入组：
1. **`TRIG-1 (API_TIGHTEN_OR_PRICE)`：** 对既有免费/低价公开第三方 API 新增付费阶梯、将既有公开接口速率上限削减 `>= 1/2`（`50%`）、或宣布废弃已文档化的公开读写/第三方客户端端点。
2. **`TRIG-2 (FEE_OR_BILLING_TIGHTEN)`：** 上调平台抽成/佣金 `>= 2/100`（`200 bps`）、新增强制绑定自有结算通道、或引入按安装/运行时/席位计费的新增收费条款。
3. **`TRIG-3 (LICENSE_OR_FORK_TIGHTEN)`：** 将 OSI 认证开源许可变更为非 OSI/更严格许可（如 SSPL/BSL/专有）、收紧贡献者许可协议（CLA）、或限制 SDK/源码再分发与分叉权限。
4. **`TRIG-4 (INTEROP_OR_EXPORT_TIGHTEN)`：** 移除、付费化、限流或技术封锁既有的批量数据导出、联邦互操作协议或第三方客户端/插件兼容接口。
5. **`TRIG-5 (GOVERNANCE_OR_MOD_TIGHTEN)`：** 缩减或撤除既有利益相关方投票权、社区治理章程席位、申诉/仲裁通道或第三方社区管理工具准入权限。

### 1.4 严格去污染、时间窗切分、两阶段冻结与先验知情审计（Fail-Closed）
1. **4 个归档发现旧案与母公司硬排除（Exact Discovery Quarantine）：**
   - 永久排除：`Reddit`（2023 API 定价 / Apollo / Narwhal）、`Wizards of the Coast / Hasbro`（2023 D&D OGL → CC-BY-4.0）、`Google Ad-Tech`（2019 Unified Pricing Rules / Last Look）、`Oracle / Sun / OpenOffice → LibreOffice / TDF`（2010–2012）。
   - **母公司隔离：** 排除 `Reddit Inc.`、`Hasbro / Wizards of the Coast`、`The Document Foundation / Apache OpenOffice` 及 `Google Ad Manager / AdX / AdSense` 的**全部年份事件**。主统计口径完全排除上述 4 家母公司集团；Alphabet/Oracle 下完全独立业务线若经名录落入，仅标记 `conglomerate_sensitivity = true` 供敏感性附表，严禁计入主样本量 $N$。
2. **聚类去重与母公司独立性敏感性检验：**
   - **主口径（平台—接口聚类去重）：** 同一 `(entity_slug, interface_cluster)` 在任意连续 `730` 天内至多入组 1 次主事件（机械取最早触发 $t_0$），$(t_0, t_0 + 730\text{d}]$ 内全部后续变更计入 Block C。
   - **独立性敏感性检验（`SENS_ONE_PER_PARENT`）：** 强制运行「每家独立母公司仅保留最早 1 起事件」的严格子样本复算（由 `G0-N` 保证独立母公司 `>= 16` 家）。
3. **无间隙两阶段时间窗与代码先行冻结（严格切分于 $t_0$）：**
   - **Stage 1（严格事前域 `(-∞, t_0]`，零 $t_0$ 后信息）：** 常规基线与 Block B/成本冲击读 `[t_0 - 365d, t_0]`，`R2a` 成本率/亏损读 `[t_0 - 2FY, t_0]`，`R1b` 并购/13D/上市意向读 `[t_0 - 24m, t_0]`（S-1/IPO 意向 `[t_0 - 18m, t_0]`），`R2c` 产品账龄读 GA 至今，`FEDFUNDS` 严格读 **$t_0$ 前一完整日历月**。
   - **代码先行冻结铁律：** 在任何 Stage 2 结局文档被抓取或编码之前，**必须将 `PROTOCOL.md`、全部可执行脚本（`gate0_supply_audit.py`、`calibrate_discovery.py`、`score_heldout.py`、`freeze_stage1.py`、`test_t16_gate0.py` 与 `t16_engine/*.py`）、全部 Stage 1 原始字节档案、编码表及 `gate0_supply_audit.json` 一并写入 `FREEZE-SPEC-STAGE1.json` 并提交 git 冻结！** Stage 2 开始后禁止修改评分脚本任何 1 字节。
   - **Stage 2（连续全段结局域 `(t_0, t_0 + 730d]`）：** Stage 1 冻结后，无间隙抓取 `(t_0, t_0 + 730d]` 全部一手条款 diff、快回调记录、Block A-Post 财报及队列遥测，由两名独立编码员互不可见对方草稿逐项独立双编，分歧按 `SZZ-strict-v4` 级一手条款 diff 审计裁决并落盘至 `data/dual_coding_audit.json`。
4. **回顾性先验知情披露与剔除敏感性分析（直面非真盲测局限）：**
   - 每名编码员在接触某事件 Stage 1 档案前预先登记 **`coder_prior_familiarity ∈ {NONE, PARTIAL, FULL}`**（随 Stage 1 冻结）。Stage 2 报告强制单列 **`SENS_UNFAMILIAR_ONLY`**（剔除任一编码员标记 `FULL` 事件的敏感性复算，不足则标 `UNDERPOWERED`）。

---

## 2. 非循环、去主观标签的客观变量体系（Block A-Pre / A-Post / B / C）

严格遵循 `MID-2026-10` §2 与 `独 ⊭`：**全部变量禁止出现 `generative`、`degenerative`、`enshittified`、`predatory`、主观体验打分或媒体情绪分**。全部数值采用精确整数、精确有理数 `Fraction`（`"p/q"`）或可由一手条款 diff 机械判定的离散谓词；缺失值一律记为 `null` 或 `"MISSING_UNREPORTED"`，**零插补**。

### 2.1 Block A — 局部平台／组织指标（严格拆分 `A-Pre <= t_0` vs `A-Post > t_0`）

| 阶段 | 变量 ID | 客观定义与时间窗 | 数据类型（零浮点） | 实证角色 |
|---|---|---|---|---|
| **Stage 1 (`A-Pre`, `<= t_0`)** | `A0_pre_rev_2fy_cents` | $t_0$ 前最近两个完整财年的审计总营收（整数美分）及同比增速 | `[int\|null, int\|null]` / `Fraction` | 供 `G0-OBS(i)` 预检与 `R1b`/`R2a` 严格事前计算 |
| **Stage 1 (`A-Pre`, `<= t_0`)** | `A0_pre_op_margin_bps`, `A0_pre_cogs_ratio` | $t_0$ 前最近两财年营业利润率（整数 bps）与 COGS/Revenue（精确 `Fraction`） | `int` / `Fraction` / `null` | 供 `R1b`/`R2a` 计算（零事后泄露） |
| **Stage 1 (`A-Pre`, `<= t_0`)** | `A0_pre_active_users` | $t_0$ 前最近一期官方披露的核心活跃指标（精确整数） | `int` / `null` | 供 `G0-OBS(i)` 核验与 `A4` 基线分母 |
| **Stage 1 (`t_0` 当日)** | `A3_announced_price_delta` | $t_0$ 公告名义抽成变动（整数 bps）或标准档单价比 $P_{t_0}/P_{\text{pre}}$（原免费记 `"FREE_TO_PAID"`） | `int` / `Fraction` / 枚举 | 客观刻画首轮经济抽取幅度 |
| **Stage 2 (`A-Post`, `> t_0`)** | `A1_rev_yoy_6m`, `_12m`, `_24m` | 公告后 6m/12m/24m 审计收入同比变化 $(Rev_{t_0+h} - Rev_{t_0})/Rev_{t_0}$ | `Fraction` / `null` | 检验 `T4`（`H_PB` 分岔前局部前缀） |
| **Stage 2 (`A-Post`, `> t_0`)** | `A2_margin_delta_bps_12m`, `_24m` | 营业利润率／毛利率 12m 及 24m 变动（整数 bps） | `int` / `null` | 事后经营对照 |
| **Stage 2 (`A-Post`, `> t_0`)** | `A4_active_users_delta_6m`, `_12m`, `_24m` | 平台自报核心活跃指标 6m/12m/24m 同比变化 | `Fraction` / `null` | 与 `A1` 共同构成 `A5_local_health_pass` |
| **Stage 2 (`A-Post`, `> t_0`)** | `A5_local_health_pass(T)` | 无自由参数固定布尔商规则：在分岔前检查点 $T \in \{6\text{m}, 12\text{m}\}$ 为 `True` 当且仅当 `A1_rev_yoy_T >= 0` 且 `A4_active_users_delta_T >= -1/20`（缺任一项记 `null`） | `bool` / `null` | 构造 `T4` **`A5` 商空间监控器盲区**（`验 ⊭`） |

### 2.2 Block B — 底座与纠错权限事前特征（严格测 `[t_0 - 365d, t_0 - 1d]`，6 个正交无双计原语）

| 维度 | 变量 ID | 严格事前客观操作定义（仅查 $t_0 - 1\text{d}$ 前一手文档） | 编码值 |
|---|---|---|---|
| **B1 · 迁移与导出成本** | `B1a_no_open_bulk_export` | $t_0 - 1\text{d}$ 是否缺少免费、自助、机器可读开放格式全量内容+关系图/元数据导出接口？`1`=缺失/付费/需审批；`0`=开放自助 | `{0, 1}` |
| | `B1b_workflow_contract_lock` | 下游是否受限于不可跨平台迁移的专有运行时/SDK、不可携带身份/结算通道或已预收多年订阅承担？`1`=是；`0`=否 | `{0, 1}` |
| | `B1c_notice_days` *(辅助)* | $t_0$ 初始公告日到公告载明强制生效日之日历天数（`short_notice := (< 90)`） | `int` (`>= 0`) |
| **B2 · 独立可运行替代与开源规范** | `B2a_has_runnable_alt` | $t_0 - 1\text{d}$ 是否存在 `>= 1` 个独立第三方维护、无需原平台运行时许可即可承接 `>= 4/5` 核心工作流的替代实现？ | `{0, 1}` |
| | `B2b_irrevocable_open_spec` | 变更前核心代码库/格式/协议是否采用不可单方撤销的 OSI 认证开源许可或公开标准规范？（**唯一计分位，不重复计入 `B3a`**） | `{0, 1}` |
| | `B2c_independent_dist_rail` | 替代方案是否可通过至少一条不受原平台控制的分发渠道触达终端用户？ | `{0, 1}` |
| **B3 · 制度与集体非可撤回制衡** | `B3a_institutional_recourse` | $t_0 - 1\text{d}$ 是否存在**独立于原平台许可与 `B2b` 源码许可之外的制度／集体执行制衡**？（仅限：(i) 已生效法定监管/反垄断/互操作强制令；(ii) 原平台董事会受章程上限 `<= 1/3` 约束的独立多方治理基金会；(iii) 至少 1 家大型独立下游分发商/云厂商已在生产环境运行多宿主切换通道） | `{0, 1}` |
| | `B3b_internal_feedback_revocable` *(独立诊断位)* | 原平台自有内部反馈渠道是否均保留单方随时修改/关闭权？（**不强制与 `B3a` 互斥**，不纳入 `S_recourse`） | `{0, 1}` |
| | `B3c_cohort_rev_share` *(辅助)* | 受影响生态方事前 10-K/分部披露贡献占比（`"LOW" \| "MED" \| "HIGH"` 或 `"p/q"`） | 枚举 / `Fraction` / `null` |

- **零调参事前结构制衡分（精确有理均值）：**
  $$S_{\text{recourse}}(e) = \frac{(1 - B_{1a}) + (1 - B_{1b}) + B_{2a} + B_{2b} + B_{2c} + B_{3a}}{6} \in \left\{0, \tfrac{1}{6}, \dots, 1\right\}$$
- **事前固定体制划分（严禁看结局移动切点）：**
  - `LOW_RECOURSE_LOCKED`：$S_{\text{recourse}} \le 1/3 \land B_{3a} = 0$ → `M_RP` 预测 `+1`；
  - `HIGH_RECOURSE_CONTESTABLE`：$S_{\text{recourse}} \ge 2/3 \lor (B_{3a} = 1 \land B_{2a} = 1)$ → `M_RP` 预测 `-1`；
  - `INTERMEDIATE`：其余 → `M_RP` 预测 `0`。

### 2.3 Block C — 二次政策走向、队列筛选与上游信道账本（严格归属 Stage 2，连续覆盖 `(t_0, t_0 + 730d]`）

1. **主结局变量 $R_e \in \{-1, 0, +1\}$（去循环、互斥完备，按顺序唯一判定）：**
   - **`-1`（`ROLLBACK_OR_OPEN`）：** 在 $(t_0, t_0 + 730\text{d}]$ 内（含 `<= 30d` 快速回调）正式撤回 $t_0$ 核心收紧条款并恢复事前等价条件（且至 $t_0 + 730\text{d}$ 未复辟），或将目标接口/代码库移入不可单方撤销开源许可、独立治理基金会或法定互操作协议；
   - **`+1`（`TIGHTEN_FURTHER`）：** 不满足 `-1`，且在 $(t_0, t_0 + 730\text{d}]$ 内在同一或相邻接口实施 `>= 1` 项新增限制性变更且于 $t_0 + 730\text{d}$ 仍生效（防 PR 洗白，按条款 diff 编码；**绝不引用 `S_recourse` 定义结局**）；
   - **`0`（`HOLD`）：** 既不满足 `-1` 也不满足 `+1`。
2. **`C2_recourse_delta` $\in \{-1, 0, +1\}$：** $t_0 + 730\text{d}$ 重测 $S_{\text{recourse}}^{(24\text{m})}$ 之变动符号（仅用于 `R2`/`PR-2`，不用于 `T4`）。
3. **异议者差异流失 `C3`（防快回调逆因果）：**
   - 异议窗严格截断于 $W_{\text{obj}}(e) = [t_0 + 1\text{d},\; \min(t_0 + 30\text{d},\; t_{\text{rev}} - 1\text{d})]$；若 $t_{\text{rev}} \le t_0 + 3\text{d}$ 标 `FAST_REVERSAL_EXCLUDED_FROM_C3B` 单列。
   - 仅当可测全队列实际产出率时报告真实坎帕拉差 $\delta_{\text{Kampala}} = r_{\text{ret}} - r_{\text{full}}$（原案 `5099/5723 - 5153/5826 = 216155/33342198`）；撤除代数恒等式 $r_{\text{ret}} - r_{\text{ITT}} > 0$ 作为假设检验。
4. **上游返回信道证据账本 `C4_return_channel_evidence`：** 枚举多选（`OFFICIAL_CITES_USER_OR_DEV_EXIT`、`OFFICIAL_CITES_FORK_OR_MIGRATION`、`SEC_FILING_CHURN_RISK_DISCLOSURE`、`BINDING_REGULATORY_OR_COURT_ORDER`、`UNMAPPED_YET_INTERNAL_BLACKBOX`）。

---

## 3. 三个最强简单对手（R1 / R2 / R3）、零特征基线与相反预测子集

- **`R1`（市场集中度 + 事前财务/利率/并购压力）：** `R1a_high_conc`（市占 `>= 2/5` 或 CR2 `>= 3/5` 且前二）与 `R1b_fin_pressure`（亏损+IPO/融资时间表、`t_0` 前一完整月 `FEDFUNDS >= 3/100` 且增速降 `>= 1/10`、或 24m 内并购/LBO/13D）。`(1,1)→+1`, `(0,0)→-1`, 其余 `0`。
- **`R2`（早期补贴退坡 / 基建成本冲击 / 生命周期）：** `R2a_subsidy_unwind`（原 `$0` 边际费且 2FY COGS `>= 3/10` 或亏损）、`R2b_infra_cost_shock`（365d 内算力/流量/爬虫冲击）、`R2c_lifecycle_mature`（GA `>= 7` 年）。`(R2a=1 ∨ R2b=1)→0`, `(0,0,0)→-1`, `(0,0,1)→0`。
- **`R3`（路径替代率 `R3a`）：** 当 `G0-OBS(ii)` 通过时，若 `LOW_RECOURSE_LOCKED` 组中位数 `R3a >= 3/4` 且中位数 `C2 >= 0`，触发 `PR-2`（`PREMISE_REJECTED`）；若 `G0-OBS(ii)` 未过则标 `UNOBSERVED_TELEMETRY_LIMITED` 并封顶主裁决为 `PARTIAL`。
- **零底座特征参考基线（`DE-24`）：** `B0_always_hold`（恒 `0`，入 `K_BASE` 硬底线）、`B1_majority_class_loo`、`B2_shock_type_loo`。
- **核心相反预测子集与总分歧集：**
  - `D1`：`R1a=1 ∧ R1b=1 ∧ HIGH_RECOURSE_CONTESTABLE`（R1 `+1` vs `M_RP` `-1`）；
  - `D2`：`(R1a=0 ∨ R1b=0) ∧ LOW_RECOURSE_LOCKED`（R1 `-1/0` vs `M_RP` `+1`）；
  - `D3`：`(R2a=1 ∨ R2b=1) ∧ LOW_RECOURSE_LOCKED`（R2 `0` vs `M_RP` `+1`）；
  - `D_R1_disagree := {e : M_RP(e) ≠ R1(e)}`、`D3_disagree := {e : M_RP(e) ≠ R2(e)}`（三分类双错致实现分歧对 $m_r = b_r + c_r \le |D_{r,\text{disagree}}|$）。

---

## 4. 统计方法、零浮点冻结口径与 `mirror/` 离线校验契约

1. **零浮点与严格解析：** 纯 Python 3.11+ 标准库，零浮点字面量/转换、零裸 `assert`，自研解析器统一 `parse_float=_reject_float_constant, parse_constant=_reject_float_constant`（对齐 [`mirror/empirical_status.py#L472`](../../../mirror/empirical_status.py#L472)），兼容 [`mirror/freeze_locks.py#L589`](../../../mirror/freeze_locks.py#L589)。
2. **四项预注册非参数检验：**
   - **`T1`：** 精确双侧 McNemar + **动态重排 Holm-Bonferroni**（`1/40`, `1/20`；每次 `K4` 或 Fragility 翻转后重排）+ `acc(M_RP) > acc(B0_always_hold)`；
   - **`T2`：** Jonckheere-Terpstra `S_recourse` vs `-R_e`（$N \le 14$ 精确枚举；$N > 14$ 标为**蒙特卡洛置换估计**，PRNG 种子派生自 **`FREEZE-SPEC-STAGE1.json` SHA-256**），要求 **`T_obs > 0 ∧ p < 1/20`**；
   - **`T3`：** 完整观测精确整数 Wilcoxon DP（$n_{\text{nonzero}} \ge 10$，底线 $\ge 6$，$W^+ > W^-$，$p < 1/20$）+ **唯一合法缺失对抗最坏界：严格单调精确双侧二项符号检验**作用于 $\Delta_{\text{sel}}^{\min}$（因 Wilcoxon 下界不单调，反例 `[1..7,-8,9,10]/10` `25/512 → 15/256`；下界 Wilcoxon 仅列敏感性附表）；
   - **`T4`：** **`A5` 商空间局部监控器盲区**（分岔前 `6m/12m` 检查点、零自由参数 `A5_local_health_pass == True`、$\max(|\Delta A1|, |\Delta A4|) \le 1/10$ 经验邻近、$R_{\text{open}} = -1$ vs $R_{\text{encl}} = +1$、**`>= 3` 对且 LOO 稳健**）。
3. **两阶段冻结与 `status.json`：** `FREEZE-SPEC-STAGE1.json`（用 `"locked_files_sha256"`，绝不自引用自身，不锁易变 `mirror/`）锁定协议、全部评分脚本、Discovery 与 Stage 1；`FREEZE-SPEC.json` 逐字节继承并追加 Stage 2。`SUPPLY_LIMITED` 时 `status.json` 写 `overall_verdict: "INCONCLUSIVE"` 且 `freeze_spec_path` 指向 `FREEZE-SPEC-STAGE1.json`。

---

## 5. Gate 0 硬门槛、严格互斥裁决树与单次 `v1` 停机线

### 5.1 Gate 0 五项合取准入门槛（严限 Stage 1 `<= t_0`，零 $t_0$ 后信息）
- **`G0-N`：** $N_{\text{val}} \ge 24$（跨 `>= 16` 家独立母公司，`S1/S2/S3` 每层 `>= 4` 起）；
- **`G0-VAR`：** `n(LOW_RECOURSE_LOCKED) >= 8` 且 `n(HIGH_RECOURSE_CONTESTABLE) >= 8`；
- **`G0-DIFF`：** `|D1 ∪ D2| >= 12`（`|D1| >= 4, |D2| >= 4`）且 `|D3_disagree| >= 12`（`|D3| >= 6`）；
- **`G0-OBS`：** (i) 仅核 `Block A-Pre <= t_0`：`>= 3/4` 具备审计财务/活跃事前基线（未过则全案 `SUPPLY_LIMITED`）；(ii) `>= 10` 起具备公开事前队列 $U_{\text{pre}}$（$|U_{\text{pre}}| \ge 20$，事前可追踪率 `>= 3/4`；仅 (ii) 未过则 `H_SC`/`PR-2` 锁为 `SUPPLY_LIMITED_TELEMETRY` 且主裁决封顶 `PARTIAL`）；
- **`G0-IRR`：** 独立双编 100% 样本 Stage 1 Block B 精确一致率 `>= 9/10`（单项原语 `>= 17/20`）。

### 5.2 严格互斥 Step 1 → Step 6b 裁决树
对两路对手 $r \in \{\text{R1}, \text{R2}\}$ 按唯一优先序定四态：**`UNDERPOWERED(r)`**（$m_r < 6$）→ **`REVERSE_LOSS(r)`**（$c_r > b_r$ 或 `cruc` 上 $m_{\text{cruc}} \ge 4 \land c_{\text{cruc}} > b_{\text{cruc}}$）→ **`WIN(r)`**（唯一 `K4` 归口：观测与 `K4` 对抗赋值重排 Holm 后均保持 $m \ge 6 \land b > c$ 显著且 `cruc` 上 $b_{\text{cruc}} > c_{\text{cruc}}$）→ **`NULL_TIE(r)`**。主裁决首次命中即定案：
- **Step 1 `SUPPLY_LIMITED`** (`INCONCLUSIVE`, `freeze_spec_path = FREEZE-SPEC-STAGE1.json`)
- **Step 2 `PREMISE_REJECTED`** (`DEFEATED`: `PR-1` 或 `G0-OBS(ii) ∧ PR-2`)
- **Step 3 `DEFEATED`** (`DEFEATED`: `K_BASE` ∨ `K_FPR` ∨ `K_REV` ∨ `K_BOTH_FAIL`)
- **Step 4 `INCONCLUSIVE`** (`INCONCLUSIVE`: 双路 `UNDERPOWERED`)
- **Step 5 `PASS`** (`PASS`: `WIN(R1) ∧ WIN(R2) ∧ T2 ∧ T4 ∧ G0-OBS(ii)`)
- **Step 6a `PARTIAL`** (`PARTIAL`: `WIN(R1) ∧ WIN(R2) ∧ T2 ∧ T4 ∧ ¬G0-OBS(ii)`)
- **Step 6b `MIXED`** (`MIXED`: 其余单胜或双胜缺 `T2`/`T4`)

### 5.3 单次 `v1` 停机线（严守 `DE-14`）
本协议仅授权单次冻结执行（`v1`）。若返回 `SUPPLY_LIMITED`、`PREMISE_REJECTED` 或 `DEFEATED`，**默认全案停机结案**——严禁调权重、移切点、放宽触发器或自动滑入无实证锚点的纯形式扩展；任何后续重启必须转为**前瞻性实时登记研究**并经 Ren 明确批准。

---

## 6. Layer 1 Discovery 校准层物理隔离（4 个归档旧案，权重恒为 `0/1`）

4 个归档旧案（`Reddit/Apollo/Narwhal`、`D&D OGL → CC`、`Google Ad-Tech`、`OpenOffice → LibreOffice / TDF`）物理隔离于 `data/discovery_calibration/`（`scoring_weight = "0/1"`），仅用于字段边界核验、防 PR 洗白 diff 锚点与离线烟测，**零拟合参数传入 Layer 2**。`score_heldout.py` 与 `gate0_supply_audit.py` 在任何统计计算前强制校验 Layer 1/2 零实体/母公司/域名/SHA-256 重叠，命中即抛出 `CONTAMINATION_ERROR`。
