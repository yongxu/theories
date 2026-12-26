# `v0.1b` 实验 B 工程代价度量与可证伪准出规范（`STOP-2` Cost Spec）

> **日期：** 2026-12-17  
> **状态：** **`v0.1b` 开测前冻结规格（Pre-Exp-B Freeze）。** 依 [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §4.2、§5.2–§5.3 冻结 `STOP-2`（`3×` 工程代价红线）度量口径、`D-Ledger` vs `D-Phi` 对等预算规则、实验 B 三靶标范围与 `MultiSeasonRegen` / `Handoff.after` 两项 Lean 引理的机器核验与证伪标准。  
> **上游依据：** [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §2.2、§3、§4.2、§5.3；[`24-v4-review-claude-opus.zh.md`](24-v4-review-claude-opus.zh.md) P1-1、P1-9、P2-10；[`25-v4-review-astra.zh.md`](25-v4-review-astra.zh.md) P0-03、P1-08、P1-10、§7.3；[`AGENTS.md`](../../../AGENTS.md)；[红牌登记簿](../../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)（`DE-10`、`DE-19`、`DE-24`、`DE-29`）。  
> **退役说明（2026-12-18）：** 原拟定下游 `28-exp-d-preregistration-draft.zh.md`（`N = 80–120` 临床发表级前瞻盲锁 `Exp D`）已依 `AGENTS.md` 第三把尺子正式退役（快照保存于 `refs/salvage/retired-exp-d-20261218`），本文保留 Option B 收敛评估与 `STOP-2` 确定性成本规则历史，不宣称 `ΔΦ` 统计显著优于 `D-Ledger`；`M_AUDIT` 人工计时维持 `PENDING_REAL_HUMAN_TIMING` 暂缓。

---

## 一、设立本规范的原问与反「过家家」边界

1. **原问：** 加入极薄 `Φ` 层（`UseDecl` + `EvalUse` + 四重前置门）后，在实验 B 的 3 个真实靶标上，其**可量化工程与审计成本**相对「普通 Lean + 轻量强类型回执账本（`D-Ledger`）」究竟放大了几倍？当成本超过 `3×` 却未捕获 `D-Ledger` 漏掉的真实分裂/结构缺陷时，我们必须有毫不含糊的停机触发器（`STOP-2`）。
2. **禁止事后改口径（`DE-14` / `25` P1-10）：** `STOP-2` 的分子、分母、行计数规则、工时记录与退化豁免均在 `v0.1b` 写第一行原型代码之前于本文冻结；实验 B 启动后不得因某一项超标而事后切换度量单位或剔除人工审查工时。
3. **共享基座前置：** 本文假设 `v0.1a`（[`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §4.2 第 1 项 `A1–A6`）已作为共同前置完成；`v0.1a` 已修复的 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py) 与 [`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 基础漏洞**不重复计入** `D-Ledger` 或 `D-Phi` 的边际增量成本。

---

## 二、实验 B 的 3 个冻结靶标与受控 `Obligs` 语法

实验 B **严格限定**在以下 3 个既有仓库靶标上运行（严禁扩充靶标池来摊薄单靶标 `Φ` 成本）：

| 靶标 ID | 靶标名称与冻结源码锚点 | 拟捕获的典型解释/边界缺陷 |
|---|---|---|
| **`T-B1`** | **`AgreeRefutesClosedCert`（10 绑定器跨核桥）**<br>[`AgreeRefutesClosedCert.lean`](../../../wen/bridges/AgreeRefutesClosedCert.lean)（`WenStatement` `#L61-L73`、`DaoStatement` `#L100-L112`、`daoFromWen`/`wenFromDao` `#L147-L165`）、[`01_c1_four_laws.wenz#L144-L175`](../../../wen/wen-native/01_c1_four_laws.wenz#L144-L175)（首分支不用 `hYes` 见 `#L158-L159`）、[`Observation.lean#L258-L266`](../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) | 10 个全称绑定器中 `hYes` 在首分支未进入依赖锥；跨桥变量重命名/弱化、或错把 `agreeRefutesClosedCert` 用于未闭合/错域谓词时的槽位失配与 `WallTaint` 传播 |
| **`T-B2`** | **`BayTraj` vs `FisheryParams`（多季渔业与雪蟹口径边界）**<br>[`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean)（`BayTraj` `#L105-L116`、`FisheryParams` `#L230-L237`、`multiSeasonSustainabilityIff` `#L380-L384`、`toBayTraj` `#L429-L447`）及本章 §5.1 新增跨季求和引理 | `FisheryParams`（封闭内生 brood 阈值）与 `BayTraj`（开放外源 `regen`） trajectory class 混淆、`floor = 0` 空真、`season_harvest` 日历年/渔季窗口错位及 `actualInD` 缺失导致的域逃逸 |
| **`T-B3`** | **有限 `Handoff.Channel`（主动扰动探针与测后恢复）**<br>[`Handoff.lean#L20-L57`](../../../formal/Dao/Core/Kernel/Handoff.lean#L20-L57)（`Range`/`Channel`/`Common`/`after`/`Covers`）、[`TimelyObservation.lean#L89-L111`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L89-L111)（`ProbeSpec`/`TimelyOK`）及本章 §5.2 新增有限 `Handoff.after` 引理，对接 [`thermometer.py#L381-L505`](../../../mirror/thermometer/operational.py#L381-L505) | 把探后状态改变（如存量 `5 → 4`）的探针误当只读 `s' = s`、探前某报告分支进入无恢复动作绝境（[`25` P0-03](25-v4-review-astra.zh.md#L174-L185)）、以及 `B'_o = ∅` 错判为纯物理模型证伪而非 `Inconsistent (悖)` |

### 2.1 受限 `Obligs` 语法与拒收规则（闭合 [`25` P1-10](25-v4-review-astra.zh.md#L341)）

依 [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §2.2(1)，实验 B 中 `phiRef` 的 `Obligs` 提取器**仅接受以下可判定 AST 子片段**，超出即 fail-closed 判为 `Unresolved`（禁止退回自由文本正则或启发式猜测）：

1. **允许构造：**
   - 顶层无自依赖的显式全称望远镜 `∀ (x₁ : τ₁) ... (xₙ : τₙ), P₁ → ... → Pₘ → Q`；
   - 沿已核验 `depEdges` 消耗路径展开的非递归有限透明结构体（`structure` 且所有投影字段显式声明在 `UseDecl.openSlots` 中，如 `BayTraj`、`FisheryParams`、`Handoff.Channel` 有限实例）；
   - 显式分离的三组字段集合：`proofUsedFields`（定理/桥证明项实际引用的绑定器或字段）、`carrierRequiredFields`（类型载体构造所需字段）、`targetClaimFields`（现实应用命题点名的字段）。
2. **强制拒收为 `Unresolved` 的输入（不得静默放行）：**
   - 存在高阶未知谓词回调、隐式类型类合成黑箱或未展开递归定义（无法在有限深度内列出字段依赖）；
   - `depDAG` 存在自循环或 `targetClaim` 出现在前提槽位（违反 §2.2(3)(c) `antiCircularity`）；
   - `OpenSlot` 缺失任一主键字段 `(slotId, targetRef, epoch, role, scope, unit, source, slotTy, tag)`，或 `BindingId` 结构元组不唯一。

---

## 三、`STOP-2` `3×` 工程代价精确度量口径（Frozen Cost Rubric）

### 3.1 计分范围与防作弊边界

对两个受试配置——**`D-Ledger`**（基线：普通 Lean + 轻量强类型回执账本，**无** `UseDecl`/`EvalUse`/四重前置门）与 **`D-Phi`**（`D-Ledger` + `v0.1b` 极薄 `Φ` 原型）——在相同三靶标 `T-B1`、`T-B2`、`T-B3` 上分别统计两类实体成本：
- **通用引擎层（一次投入，不按靶标重复计数）：** 为支持实验 B（及后续实验 D）而新增或修改的 Python/Lean 框架代码（`D-Ledger` 的轻量强类型账本引擎 vs `D-Phi` 在其之上增加的 `UseDecl`/`EvalUse`/槽位折叠/`WallTaint`/四重门引擎）。
- **逐靶标适配与声明层（按 `T-B1 + T-B2 + T-B3` 累计）：** 为每个靶标编写的 Lean 桥接/引理适配、Python 适配、JSON/YAML 声明（如 `UseDecl`、`OpenSlot` 列表）与验证用例绑定。

### 3.2 三项可审计基础度量（0 模糊估计、确定性脚本可复算）

所有代码与声明指标由冻结后的只读计数脚本（`v0.1b` 内置计数器，纯 Python `ast` + `tokenize` + `Fraction`，**0 浮点、0 裸 `assert`**）从磁盘文件确定性提取：

| 度量代号 | 精确名称 | 确定性计数规则 | 防压缩/防灌水约束 |
|---|---|---|---|
| **`M_LOC`** | **有效非注释源代码行数**（Non-comment, non-blank LOC） | 对全部专属增量 `.py`、`.lean` 文件逐行统计：**剔除**纯空白行、纯注释行（Python `#`、Lean `--` 与 `/- ... -/` 块注释、Python 独立文档字符串 `"""..."""`）、纯导入语句重排；仅统计含可执行语句、类型定义、定理声明/证明步或数据结构字段的物理行。 | **单行上限 `≤ 100` 字符 + 语句折算保底：** 若单物理行出现多个分号 `;` 拼接语句或超长嵌套字面量，每超过 `1` 条独立 AST 语句/字段另计 `1` 行等价 `M_LOC`，封堵把 20 条逻辑塞进 1 行压低 `LOC` 的作弊。 |
| **`M_SPEC`** | **规格与适配声明有效单元数**（Spec & Adapter Lines / Fields） | 对每靶标的声明与适配文件（JSON 声明、`UseDecl`/`OpenSlot` 绑定、强类型账本 Schema 约束、靶标专用 Lean/Python 适配）统计：**所有非注释非空数据字段行 + 声明键值对总数（叶节点键值对或显式 `OpenSlot` 条目按 `max(非空物理行, 1)` 计）**。`D-Ledger` 仅计其强类型 Schema/回执约束声明；`D-Phi` 计 `D-Ledger` 全部声明 **加上** `UseDecl`、`OpenSlot`、`depEdges`、`phiRef` 及四重前置门声明。 | 禁止将 `D-Phi` 槽位声明外包给未计数的动态生成器或隐式外部配置文件；任何自动生成的 `UseDecl` 必须同时计入生成器的 `M_LOC` 与生成物的 `M_SPEC`（或按 §3.3 显式标明固定成本 vs 边际成本）。 |
| **`M_AUDIT`** | **人工编写与独立审查工时**（Human Authoring + Audit Hours，单位：小时，精确到 `0.05 h = 3 min`，用 `Fraction` 表示） | 由两项实地计时之和构成：<br>1. `H_author`：从冻结基线起，为某臂编写及调试靶标声明/适配/引理直至通过正负测试的实际人工时间（含审查修改时间，不含外部等待编译时间）；<br>2. `H_review`：交由**未参与该靶标编写的独立审阅者**（或盲审复核员）从零核对「声明是否真覆盖原问语义、是否存在 `actualInD`/循环逃逸、正负变异是否成立」所需的人工审计时间。 | 严禁用 AI 自动吞吐量掩盖人类核验负担；哪怕 `UseDecl` 全自动生成，**独立人工审计 `D` 与目标原意是否一致的 `H_review` 必须如实计时入账**。 |

### 3.3 `3×` 比值定义与 `STOP-2` 触发公式

分别定义总成本比（Total Cost Ratio，含 `D-Ledger` 共享基座）与**更严格的非共享增量审查口径**，均以精确有理数 `Fraction` 计算：

1. **各单项绝对倍率（对三靶标汇总 `Σ(T-B1, T-B2, T-B3)` + 专属框架）：**
   $$R_{\text{LOC}} := \frac{M_{\text{LOC}}(D\text{-Phi})}{M_{\text{LOC}}(D\text{-Ledger})}, \qquad R_{\text{SPEC}} := \frac{M_{\text{SPEC}}(D\text{-Phi})}{M_{\text{SPEC}}(D\text{-Ledger})}, \qquad R_{\text{AUDIT}} := \frac{M_{\text{AUDIT}}(D\text{-Phi})}{M_{\text{AUDIT}}(D\text{-Ledger})}$$
   *(注：分母 $M_*(D\text{-Ledger})$ 为实施 `D-Ledger` 在三靶标及强类型回执账本上的实测总数，不含 `v0.1a` 已冻结的共用适配器存量。)*
2. **等权综合代价倍率 $R_{\text{comp}}$：**
   $$R_{\text{comp}} := \frac{1}{3}\Big(R_{\text{LOC}} + R_{\text{SPEC}} + R_{\text{AUDIT}}\Big)$$
3. **单靶标边际倍率 $R_{\text{target}}(t)$（$t \in \{\text{T-B1}, \text{T-B2}, \text{T-B3}\}$）：**
   $$R_{\text{target}}(t) := \frac{1}{3}\left(\frac{M_{\text{LOC},t}(D\text{-Phi})}{M_{\text{LOC},t}(D\text{-Ledger})} + \frac{M_{\text{SPEC},t}(D\text{-Phi})}{M_{\text{SPEC},t}(D\text{-Ledger})} + \frac{M_{\text{AUDIT},t}(D\text{-Phi})}{M_{\text{AUDIT},t}(D\text{-Ledger})}\right)$$

> **`STOP-2` 硬停机判决规则（二择一即触发）：**
> - **规则 S2-A（无独有增益即过线）：** 若在三靶标及其正面/负面语义变异集上，`D-Phi` **未能**捕获任何 `D-Ledger` 漏报的真实结构/解释分裂（`unique_captures(D-Phi \ D-Ledger) == 0`），**直接触发 `STOP-2`**（退化为 `D-Ledger` 逐例等价，连 `1.1×` 也不值得保留，依 [`25` §7.3](25-v4-review-astra.zh.md#L483) 与 [`AGENTS.md#when-to-continue`](../../../AGENTS.md#when-to-continue) 立即砍薄）。
> - **规则 S2-B（硬 `3×` 礼仪税红线）：** 若以下任一条件成立：
>   1. 综合代价倍率 **$R_{\text{comp}} > 3$**（即 $> 3/1$）；或
>   2. 任意两项单项倍率同时超 `3×`（如 $R_{\text{SPEC}} > 3 \land R_{\text{AUDIT}} > 3$）；或
>   3. 人工审计倍率单独超硬顶 **$R_{\text{AUDIT}} > 3$**（即使代码行数低，人工看不懂/审不动也构成礼仪税破产），
>   则 **立即触发 `STOP-2`**：停止将 `v0.1b` 完整 `Φ` 架构原样推进至实验 D，必须先将 `Φ` 砍薄至 $R_{\text{comp}} \le 3$ 且 $R_{\text{AUDIT}} \le 3$ 后重新过门，或直接放弃 `Φ` 仅保留 `D-Ledger`。
> - **例外豁免限制：** 仅当 $R_{\text{comp}} \le 3 \land R_{\text{AUDIT}} \le 3$ 时允许免削薄进入实验 D；**不允许**以「未来规模化后摊薄」为由豁免 `v0.1b` 的 `R_AUDIT > 3`（单靶标局部倍率若 $> 4\times$ 也须在实验 B 报告中标红并解释）。

---

## 四、`D-Ledger` vs `D-Phi` 对等预算规则（Parity Budget Rules）

为堵死 `DE-24` 与 [`24` P0-3](24-v4-review-claude-opus.zh.md#L56) 指出的「拿稻草人基线（strawman `D-Ledger`）衬托 `D-Phi`」漏洞，实验 B 与实验 D 对两臂施加以下强制对等约束：

1. **同源输入与共用修复：** `D-Ledger` 与 `D-Phi` 接收**逐字节相同**的决策期输入包与回执流（均已包含 `v0.1a` 全部修复：目标绑定、`standing == "LI"`、精确 `Fraction` 算术、`FREEZE-SPEC` SHA-256 校验、严格布尔类型、`bridges_ledger.json` schema v3 解析、`wen4_bridge` 实接口调用）。
2. **`D-Ledger` 必须实现的全部强类型能力（禁止刻意削弱 `D-Ledger`）：**
   - 必须运行真实的 Lean 4 目标存在性与 `#print axioms` 核验（当对象为形式化命题/桥时）；
   - 必须校验 `ReceiptRecord` 强类型字段、`targetRef` 精确匹配、单位/时间窗/极性一致性、`PreReg < Receipt` 时间顺序；
   - 必须检验 `ExecNorm` 权限、全局唯一定序 `seq`、`clock + max_exec ≤ deadline` 与 `brake.status != Active ∧ ¬suspendedByBrake`；
   - **允许且鼓励**工程人员用普通强类型 Python/Lean 校验把 `D-Ledger` 打磨到工程最简最优（只要不引入 `UseDecl`/`OpenSlot` 依赖锥提取、`EvalUse` 污名传递与四重前置门 `domainNonEmpty` / `universalInitCover` / `actualInD`）。
3. **投入上限与时间对等：**
   - 在实验 B 开发周期内，分配给 `D-Ledger` 的基础工程调优工时（不含纯 Lean 共享定理证明）不得低于 `D-Phi` 引擎调优工时的 `50%`，且必须经由一名对 `D-Phi` 靶标故障用例知情或持独立缺陷清单的开发者先将 `D-Ledger` 做到「按自身范式无明显低级漏判」后再冻结。
   - 两臂在实验 B 与实验 D 运行时享有**完全相同的单样本计算超时、内存上限、本地确定性标准库约束（0 网络、0 外部 LLM API 实时调优）**。

---

## 五、实验 B 两项新增 Lean 引理与语义变异的精确证伪标准

依 [`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md) §3（案例二）、§4.2 第 2 项与 [`24` P1-1](24-v4-review-claude-opus.zh.md#L65-L67)、[`25` P0-03 / P1-10](25-v4-review-astra.zh.md#L168-L186)，`v0.1b` 必须完成以下两项 Lean 引理及正面/负面语义变异门。任一引理或变异门触发下述证伪条件，均判定 **`Exp B` 对应靶标未过门（HOLD `Exp D`）**。

### 5.1 `MultiSeasonRegen` 跨季存量求和引理（靶标 `T-B2`）

1. **待补精确形式化内容（写入 [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) 并登记入 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)）：**
   - 对任意 `b : BayTraj`（满足 `harvestLe : ∀ k, b.harvest k ≤ b.stock k` 与 `balance : ∀ k, b.stock (k + 1) = (b.stock k - b.harvest k) + b.regen k`），定义前 `n` 季累计捕捞量 `cumHarvest b n : Nat`（递归求和 $\sum_{k<n} b.\mathrm{harvest}\,k$）与累计外源补充 `cumRegen b n : Nat`（$\sum_{k<n} b.\mathrm{regen}\,k$），证明精确守恒等式与封闭上限不等式：
     - **一般带补充恒等式：** `b.stock 0 + cumRegen b n = b.stock n + cumHarvest b n`（从而立即推出 `b.stock 0 ≤ b.stock n + cumHarvest b n` 与 `cumRegen b n = 0 → b.stock 0 = b.stock n + cumHarvest b n`）；
     - **无补充 / `toBayTraj` 联立推论：** 当且仅当给定非负/零外源补充上界时，可将多季实测降幅 `b.stock 0 - b.stock n` 与累计真实登陆捕捞 `cumHarvest b n` 对账，直接桥接至雪蟹条件性驳斥的算术口径（明确：若 `cumRegen b n` 未知或非零，单凭 `b.stock 0 - b.stock n > cumHarvest b n` 不单独识别死亡机制或零捕捞反事实）。
2. **机器与逻辑证伪标准（触发任一条即判该引理 `FALSIFIED / BLOCKED`）：**
   - **公理污染：** `./lakew build Dao.Alignment.MultiSeasonRegen Dao.Test.Axioms` 显示引入任何超出 `Init` 的公理（包括 `Classical.choice`、`propext`、`Quot.sound`、`sorryAx`），未守住 `#[]` 零公理标准；
   - **方向或空真退化：** 定理仅对 `stock 0 = 0` 或仅对固定常数季数（如 `n = 1`）成立，或漏掉 `cumRegen b n` 却暗中依赖 `regen k = 0` 假定而未作为显式前提写出；
   - **无法接通 `FisheryParams`：** 未能证明通过 [`toBayTraj`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L429-L447) 诱导的轨迹满足同一跨季守恒引理（且捕捞量严格为已登陆实捕 `actualCatch`，而非未兑现需求 `p.harvest`）。

### 5.2 `Handoff.after` 有限检查引理与测后执行衔接（靶标 `T-B3`）

1. **待补精确形式化内容（扩展 [`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean) 或 [`TimelyObservation.lean`](../../../formal/Dao/Alignment/Theory/TimelyObservation.lean) 并登记入 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)）：**
   - 针对有限枚举型状态集 `states : List S`、有限候选动作 `menu : List A`、有限可能报告 `reports : List O`、主动扰动信道 `ch : Handoff.Channel S D A O`、以及带有执行后状态依赖及时限/预算扣减的测后可行谓词 `TimelyOK_post (ch : Channel S D A O) (d : D) (a : A) (s_in s_out : S) (b : B) : Prop`：
   - 证明有限可判定等价定理（`#[]` 零公理）：在给定布尔判定器（`eqS`, `eqO`, `stepb`, `okPostb` 等）与覆盖假定 `hCover`、`hMenu`、`hReports` 下，**全分支测后及时可恢复策略存在性**
     $$\mathrm{Common}(X, d, a_{\text{probe}}) \;\land\; \mathrm{probeSafe}(X, a_{\text{probe}}) \;\land\; \Big(\forall o,\; (\exists t,\; \mathrm{after}\,ch\,X\,d\,a_{\text{probe}}\,o\,t) \implies \exists b \in \mathrm{menu},\; \forall t,\; \mathrm{after}\,ch\,X\,d\,a_{\text{probe}}\,o\,t \implies \mathrm{TimelyOK}_{\mathrm{post}}\,\dots\,t\,b\Big)$$
     **当且仅当**有限可执行检查函数返回 `true`（并返回具体分叉后动作选择器 $\pi : O \to B$）；
   - 同时保留对「空像报告 `after ... o = ∅`」的显式判别：当实测报告 $o_{\text{obs}}$ 满足有限域内 `∀ s ∈ states, ¬ ∃ t, step s a_probe t ∧ report ... = o_obs` 时，判别器返回 **`INCONSISTENT`**（对应 `Inconsistent (悖)`），**不得**返回可行或单方面归因于物理模型唯一证伪。
   - **代码接榫（[`mirror/thermometer.py#L381-L505`](../../../mirror/thermometer/operational.py#L381-L505)）：** 用该引理支持的显式测后状态参数（映射 `(st, r_val) -> list[post_state]`）替换 `v0.1a` 对主动扰动探针的暂行 `OPEN` 退让，并闭合 [`25` P1-08](25-v4-review-astra.zh.md#L336-L337) 列出的三处漏洞（预算/时限校验、`str(r_val)` 键碰撞、局部缺失合并误判 `TIMELY_PROBE_FEASIBLE`）。
2. **机器与逻辑证伪标准（触发任一条即判该引理 `FALSIFIED / BLOCKED`）：**
   - **公理污染或不可执行：** 引入非 `Init` 公理，或定理仅给出非构造存在性而无匹配的布尔可判定算法 + 完备/健全双向证明；
   - **探前存量泄露（`24` P1-1 反例）：** 构造 `stock_pre = 5`、`probe` 消耗后 `stock_post = 4`、`b` 要求 `stock ≥ 5`，若检查器仍放行 `b`，立即判失败；
   - **先损后绝境（`25` P0-03 反例）：** `s --a--> good (o₁)`（可恢复）且 `s --a--> bad (o₂)`（预算耗尽无恢复动作），`probeSafe = true` 且 `Common` 成立；若检查器未能**在探前阻断**发射 `a`，立即判失败；
   - **空像误归因：** 构造实测报告 `o_obs` 致 `B'_{o_obs} = ∅`；若输出不是 `INCONSISTENT / 悖` 冻结下游，或直接输出「仅物理模型被证伪」，立即判失败；
   - **单测回归未闭：** [`25` §7.2](25-v4-review-astra.zh.md#L472-L473) 对应负例（`stock 5 → 4`、一格可行一格报告缺失）在 Python `select_common_fallback` 中未全拦截。

### 5.3 反捷径语义变异门（防 `DE-19` / `DE-29`）

在 `T-B1`、`T-B2`、`T-B3` 三个靶标上，除原始正例与已知负例外，必须预设并跑通至少 **6 组保义/破义语义变异对照**（每靶标至少 1 对正变异 + 1 对负变异）：
- **正变异（必须仍放行 / `Valid`）：** 纯标识符重命名（如重命名 `hYes` 或 `FisheryParams` 字段顺序等价重构）不改变 `EvalUse` 结论；
- **负变异（必须阻断 / `Incomplete` 或 `Reopened(Refuted)`）：** 隐蔽替换 `UseDecl.admittedDomain` 使其不包含实测现态（触发 `actualInD` 失败）、修改 `unit` 或时间窗使 `BindingId` 失配、在 `depEdges` 末端节点注入未撤回 `Refuted` 回执使上游 `WallTaint` 阻断 `FENCE`、或在 `T-B1` 中把使用到的 `hNo` 改为闲置并在结论中悄悄抽换前提。若 `D-Phi` 在任一负变异上失灵，判定 **Exp B 未通过（禁入 Exp D）**。

---

## 六、实验 B 出门核对单（历史 · 下游 `Exp D` 已退役）

原计划作为下游 `Exp D`（`28-exp-d-preregistration-draft.zh.md`，现已退役，见 `refs/salvage/retired-exp-d-20261218`）解冻前提的核对项（Option B 收敛后，`exp_b` 保持冻结、`M_AUDIT` 维持 `PENDING_REAL_HUMAN_TIMING` 暂缓）：

1. [ ] `v0.1a`（`A1–A6`）已全部收口且聚焦测试绿灯，[`MIR-RRI-2`](../../../empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json) 5/5 锁完好；
2. [ ] `MultiSeasonRegen` 跨季求和引理与 `Handoff.after` 有限检查引理均合入对应 `formal/Dao/` 模块、登记入 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 且通过 `#[]` 零公理聚焦构建；
3. [ ] `T-B1`、`T-B2`、`T-B3` 的 `UseDecl` + `EvalUse` + 四重前置门（含 `actualInD`）+ `Obligs` 拒收器通过全部正负原型及 §5.3 语义变异测试；
4. [ ] `D-Ledger` 按 §4 完成对等工程对齐并记录其精确 `M_LOC`、`M_SPEC`、`M_AUDIT`；
5. [ ] 按 §3 精确复算得到 **`unique_captures(D-Phi \ D-Ledger) ≥ 1` 且 $R_{\text{comp}} \le 3$ 且 $R_{\text{AUDIT}} \le 3$**（未触发 `STOP-2`）；
6. [ ] *(已退役)* 原先要求的 `Exp C` 非阻塞自检存照与 `28-exp-d-preregistration-draft.zh.md` 截止点冻结随 `Exp D` 退役而作废。
