# Option B 收敛架构与 `exp_b2` 瘦身 `ΔΦ` 实测综合报告

> **日期：** 2026-12-17  
> **状态：** **`Option B` 主干架构确立；瘦身加法层 `ΔΦ` 作为「待 `M_AUDIT` 与独立红队终审的可选插件」有条件存活（`HOLD` 维持至人工审计与前瞻门禁签出）。**  
> **上游依据：** [`34-option-a-plus-astra-audit.zh.md`](34-option-a-plus-astra-audit.zh.md)（`P0-01`..`P0-04`、`P1-04`..`P1-10`）、[`27-v01b-stop2-cost-spec.zh.md`](27-v01b-stop2-cost-spec.zh.md)（§3 与 §4.2）、[`26-blueprint-v5-final.zh.md`](26-blueprint-v5-final.zh.md)、[`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md)  
> **下游审计：** 待 [`36-dual-track-astra-audit.zh.md`](36-dual-track-astra-audit.zh.md) 独立核验。

---

## 一、总判：Option B 确立为主干，瘦身 `ΔΦ` 仅作可选插件

针对 [`34-option-a-plus-astra-audit.zh.md`](34-option-a-plus-astra-audit.zh.md) 提出的全部阻塞项，本轮采用「双轨并行、严守 [`27` §4.2](27-v01b-stop2-cost-spec.zh.md#L84-L97) 对等规范」完成结构性收敛：

1. **主干架构定型为 Option B（[`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) 真内核导出 + 硬化强类型账本 [`D-Ledger`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py)）：**
   - 原本在旧版 `Φ` 原型里通过自由文本正则或重复校验堆砌的声明检查、绑定索引核验、公理清零与手递/执行治理，已彻底收归共享基础设施 [`common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py) 与标准强类型基线 [`d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py)。
   - `D-Ledger` 严格守在 [`27` §4.2](27-v01b-stop2-cost-spec.zh.md#L89-L93) 边界内：做强类型回执（含 V5 7 元 `SemanticKey`、归一化 `BindingId` 与防越界 `binder_index`）、Lean 存在性/`#print axioms` 零公理/类型命题摘要、强制 `HandoffTable` 证据摘要交叉校验、`actual_state_digest` 消费及 `ExecNorm`/`BrakeRecord` 治理校验，**不引入**证明分支依赖锥、`WallTaint` 或四重前置门。
2. **瘦身后的 `ΔΦ`（[`d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py)，`455 M_LOC`）并未再次触发 `STOP-2` 自动淘汰，暂以「可选有界插件（Optional Bounded Plugin）」保留，待真实人工计时 `M_AUDIT` 终裁：**
   - **`S2-A: CLEARED`：** 在双臂接收完全一致共享输入、正例错绑全部修正后，[`run_exp_b2.py`](../../../history/design-archive/nature-of-wen/exp_b2/run_exp_b2.py) 实测 **`36/36`** 全匹配。其中强化 `D-Ledger` 已对称拦截 **`11` 项**负例；`D-Phi \ D-Ledger` 仍保留 **`4` 项共享输入 `D-TB2` 域规则捕获**、**`10` 项隔离 `KernelObligsSpec` 的 `--file` 内核证明锥捕获**及 **`5` 项 `UseDecl`/`WallTaint`/锚点调换契约捕获**（非零增益）。
   - **`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`：** 按 [`27` §3](27-v01b-stop2-cost-spec.zh.md#L43-L81) 引擎+靶标同口径合并测算：
     - **View A（共享 `common.py` + `PhiExport.lean` 计入双臂）：** `R_LOC = 2483/1786 (~1.39x)`，`R_SPEC = 2713/1304 (~2.08x)`；
     - **View B（100% `PhiExport.lean` 仅计入 `D-Phi` 分子）：** `R_LOC = 2483/1162 (~2.13x)`，`R_SPEC = 2713/1011 (~2.68x)`；
     - 两种视图均满足 `R_LOC <= 3` 且 `R_SPEC <= 3`（`two_metrics_over_3x = False`，`R_AUDIT` 代数上界均为 `3/1 (~3.00x)`），但 **`M_AUDIT` 与 `R_AUDIT` 保持 `PENDING_REAL_HUMAN_TIMING`**，绝不以缺省工时提前宣告 `S2-B` 过门。
   - **为什么仍以 Option B 为收敛主干而非直接转正 `ΔΦ`：** ① 若仅计引擎层且将 `PhiExport.lean` 单列给 `D-Phi`，最坏引擎比为 `R_LOC = 1451/372 (~3.90x)`、`R_SPEC = 702/163 (~4.30x)`，提醒我们离开共享 Lean 工具链底座单独维护一套重型 `Φ` 引擎仍会跨过 `3×` 红线；② 只要后续真实独立人工审计计时显示 `R_AUDIT > 3`（或 `R_comp > 3`），依 [`27` §3.3](27-v01b-stop2-cost-spec.zh.md#L75-L80) 将立即触发 `STOP-2` 并干脆卸载 `ΔΦ` 插件，全面退回纯 Option B `D-Ledger`；③ 本文不宣称 `ΔΦ` 在统计学上显著优于 `D-Ledger`（原 `28-exp-d-preregistration-draft.zh.md` 百例前瞻盲锁门禁已于 2026-12-18 依 `AGENTS.md` 第三把尺子退役，快照保存于 `refs/salvage/retired-exp-d-20261218`）。

---

## 二、收敛后的 Option B 四层系统架构

| 层级与职责 | 核心源码锚点 | 已核验能力与收敛边界 |
|---|---|---|
| **1. Lean 4 内核导出真源** | [`formal/Dao/Test/PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean)<br>（`624 M_LOC` / `293 rule_units`） | 直接通过 Lean 4.30.0-rc2 `Environment` / `MetaM` 提取：`collectAxioms`、`Meta.forallTelescope`、`And.intro` 证明体按分支拆分（`proofIndices` / `proofBranchesResolved`）、`reduceExprDeep`（beta + zeta + `Meta.reduceProj?` 与投影函数消减）、`withTransparency .reducible` 展开 `abbrev` 高阶箭头、同模块作用域辅助遍历检测 `let rec`（移除 `.below`/`.brecOn` 后缀误判）、`conclusionPretty` 与 `structureFieldTypes`、显式 `inspectionErrors` fail-closed 上报。 |
| **2. 共享强类型基座与硬化 `D-Ledger`（主干）** | [`exp_b2/common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py)（`593 M_LOC` / `241 units`）<br>[`exp_b2/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py)（`372 M_LOC` / `163 units`） | `SemanticKey(target_ref, epoch, role, scope, unit, source, slot_ty)` + 归一化 `BindingId`（以 `binder_index` + `binder_name` + 摘要 + `SemanticKey` 判等与哈希，忽略易变 `fvar_id`）；`compute_type_digest` 涵盖 `conclusionPretty` 与 `structureFieldTypes`；`strict_member` 消除 `1 in (True,)`；`validate_receipt_strict` 与 `evaluate_d_ledger` 强制核验声明已登记、`0 <= binder_index < len(binders)`、`binder_name` 精确一致、`SemanticKey` 逐字段对齐、`requires_handoff` 必填与 `HandoffEvalResult.evidence_digest` 回执互校、`actual_state_digest` 消费、`eval_data_isolated is True` 与 `ExecNorm`/`BrakeRecord` 治理。 |
| **3. 可选极薄加法插件 `ΔΦ`** | [`exp_b2/d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py)<br>（`455 M_LOC` / `246 units`） | `evaluate_d_phi` 首位必调 [`evaluate_d_ledger`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py#L206) 并无条件继承其全部拒收与 `Inconsistent`/`Refuted`/`BLOCK` 裁决（保证 `D-Phi ⊇ D-Ledger`）；删除与 `D-Ledger` 重复的账本/手递/治理逻辑，仅保留非空 `obligs_specs` 与已登记槽位声明、内核证明分支锥检查、`verify_theorem_anchor` 全类型摘要与 `required_conclusion_terms` 核验、`AdmittedDomain` 四重前置门（使用 `strict_member`）与极简 `WallTaint` 位掩码（`KNOWN_TAINT_MASK = 15`，`TAINT_EFF` 须真实停机定理锚点）。 |
| **4. 解耦状态机与已退役试验床** | [`exp_c/verify_v5_fsm.py`](../../../history/design-archive/nature-of-wen/exp_c/verify_v5_fsm.py)（`296 LOC`）<br>`exp_d/` *(已退役)* | `exp_c` 已按 `P1-08`..`P1-10`、`P2-02` 及 [`26#L172,#L186,#L187`](26-blueprint-v5-final.zh.md#L172-L187) 对齐收口（`59/59 PASS`，仅作解耦回归自检，不作 `M0` 实证依据，守 `DE-09`/`DE-31`）；原 `exp_d/` 前瞻盲锁工具链已于 2026-12-18 依 `AGENTS.md` 第三把尺子退役并保存快照至 `refs/salvage/retired-exp-d-20261218`（历史审计前仅含合成自检）。 |

---

## 三、为什么运行时重型 `Φ` 复杂度只能属于 Lean 内核证明或极薄有界门控

从 [`exp_b`](../../../history/design-archive/nature-of-wen/exp_b/RESULTS.zh.md) 到 [`exp_b2`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md) 的两轮实证与三轮红队审计（[`32`](32-stage2-astra-review.zh.md)、[`33`](33-stage2-p0-reaudit-astra.zh.md)、[`34`](34-option-a-plus-astra-audit.zh.md)）共同印证了一条清晰的架构边界：

1. **在内核之外用 Python 重建语法/依赖推理，必然同时输掉健全性与礼仪税：**
   - 当静态依赖分析留在 Python 侧（正则、`aliases`、字符串后缀猜测）时，不仅漏掉 `let` 遮蔽、投影未消减、类型缩写 `abbrev`、嵌套 `let rec` 与证明分支错用（`P0-01`/`P1-04`），代码与声明还迅速膨胀至 `R_LOC = 473/120 (~3.94x)`、`R_SPEC = 480/143 (~3.35x)`，直接撞上 `STOP-2`。
2. **真源一旦下沉 Lean 内核，常规强类型账本（`D-Ledger`）就应承担大部分常规拦截：**
   - 过去把 `actual_state` 摘要、`HandoffTable` 强制回执、`binder_index` 界限与完整命题摘要留白，造成了人为的 `D-Phi \ D-Ledger` 假优势（`P0-02`/`P0-04`/`P1-05`）。把这些能力诚实还给 `D-Ledger` 后，强类型基线立即对称截获了 **`11` 项**现实故障。
3. **只有「跨分支证明锥约束」与「有界域隔离门」值得留在 `ΔΦ` 插件里，且必须保持极薄可卸载：**
   - Lean 4 类型检查器本身已保证定理合取命题为真，但并不自动阻止「声明了一个用不上的安全参数（如 `AgreeRefutesClosedCert` 首分支不用 `hYes`）」或「把只针对封闭走廊证明的定理应用到实测越界状态 `floor=0`（`T-B2`）」。
   - 这两件事都不需要一套庞杂的独立语言或运行时大状态机：前者只需编译期由 [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) 导出内核 `proofIndices`/`valueUsedFVars`/`isHigherOrderArrow`/`isRecursive`/`structureFieldTypes` 后做有界集合比对；后者只需在 `evaluate_d_ledger` 之上叠加一层受 `strict_member` 与 `verify_theorem_anchor` 约束的极薄 `AdmittedDomain` + `WallTaint` 门（`450 M_LOC`），可随时按开关启用或按 `STOP-2` 整层卸除。

---

## 四、`exp_b2` 瘦身 `ΔΦ` 实测全账（View A 与 View B 对照）

以下数值直接取自 [`exp_b2/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b2/cost_counter.py)、[`exp_b2/run_exp_b2.py`](../../../history/design-archive/nature-of-wen/exp_b2/run_exp_b2.py) 实跑输出与 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md)（冻结基线 [`exp_b/cost_counter.py`](../../../history/design-archive/nature-of-wen/exp_b/cost_counter.py) `5d82a05e...` 与 [`exp_b/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b/d_ledger.py) `fb153200...` 逐字节未改）：

### 1. 分文件物理行与规则单元明细

| 组件 | `M_LOC` | `rule_units` / `M_SPEC` | 口径归属说明 |
|---|---:|---:|---|
| [`exp_b2/common.py`](../../../history/design-archive/nature-of-wen/exp_b2/common.py) | `593` | `241` | 双臂共享强类型与回执校验基础 |
| [`PhiExport.lean`](../../../formal/Dao/Tools/PhiExport.lean) | `624` | `293` | View A 计入双臂共享基座；View B 100% 单计 `D-Phi` |
| [`exp_b2/d_ledger.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_ledger.py) | `372` | `163` | 硬化 `D-Ledger` 主干引擎（`D-Phi` 亦直接调用复用） |
| [`exp_b2/d_phi.py`](../../../history/design-archive/nature-of-wen/exp_b2/d_phi.py) | `455` | `246` | 瘦身后 `ΔΦ` 增量引擎（较前版 `745 M_LOC` 降 `39%`） |
| `T-B1` 构建器（[`targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py)） | `69` → `148`（`+79`） | `190` → `585`（`+395`） | `R_LOC = 148/69 (~2.14x)`、`R_SPEC = 117/38 (~3.07x)` |
| `T-B2` 构建器（[`targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py)） | `67` → `157`（`+90`） | `234` → `648`（`+414`） | `R_LOC = 157/67 (~2.34x)`、`R_SPEC = 36/13 (~2.76x)` |
| `T-B3` 构建器（[`targets.py`](../../../history/design-archive/nature-of-wen/exp_b2/targets.py)） | `61` → `134`（`+73`） | `183` → `537`（`+354`） | `R_LOC = 134/61 (~2.19x)`、`R_SPEC = 179/61 (~2.93x)` |
| 靶标合计（`T-B1 + T-B2 + T-B3`） | `197` → `439`（`+242`） | `607` → `1770`（`+1163`） | `targets.py` 全文 `989 M_LOC` |

### 2. 双口径（View A / View B）精确有理倍率与 `STOP-2` 判决

| 口径视图 | `D-Ledger` (`LOC` / `SPEC`) | `D-Phi` (`LOC` / `SPEC`) | `R_LOC` | `R_SPEC` | `R_AUDIT` 上界与门控状态 |
|---|---:|---:|---|---|---|
| **View A（[`27` §3](27-v01b-stop2-cost-spec.zh.md#L43-L81) 共享基座加法）** | `1786` / `1304` | `2483` / `2713` | **`2483/1786 (~1.39x)`** | **`2713/1304 (~2.08x)`** | 上界 `3/1 (~3.00x)`，`two_metrics>3x=False` |
| **View B（严格最坏：`PhiExport` 单计 `D-Phi`）** | `1162` / `1011` | `2483` / `2713` | **`2483/1162 (~2.13x)`** | **`2713/1011 (~2.68x)`** | 上界 `3/1 (~3.00x)`，`two_metrics>3x=False` |
| **仅引擎最坏** `(d_ledger+d_phi+PhiExport)/d_ledger` | `372` / `163` | `1451` / `702` | `1451/372 (~3.90x)` | `702/163 (~4.30x)` | 仅引擎无靶标最坏参考（提示独立封装成本边界） |
| **纯 `ΔΦ` 边际** `d_phi / d_ledger` | `372` / `163` | `455` / `246` | `455/372 (~1.22x)` | `246/163 (~1.50x)` | 仅 `ΔΦ` 纯 Python 边际增量 |
| **`M_AUDIT` / `R_AUDIT` & `R_comp`** | **`PENDING`** | **`PENDING`** | — | **`PENDING_REAL_HUMAN_TIMING`** | **`STOP-2 S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`** |
| **`STOP-2 S2-A`** | — | — | — | `36/36` 用例匹配 | **`CLEARED`**（`4` 域规则 + `10` `--file` 证明锥 + `5` 契约） |

---

## 五、收敛终判与后续退场 / 准出铁律

1. **当前工程归宿：**
   - **Option B（`PhiExport.lean` + 硬化 `D-Ledger`）为现行基准主干**；
   - **瘦身 `ΔΦ`（`d_phi.py`）作为可选边界插件保留**，不宣称其已通过 `STOP-2` 终审，也不宣称其已获准进入 `M0` 或替代 `D-Ledger`。
2. **两条立即触发退回纯 Option B 的硬开关（不讲价）：**
   - **人工审计过线退场（`STOP-2 S2-B`）：** 按 [`exp_b/M-AUDIT-KIT.zh.md`](../../../history/design-archive/nature-of-wen/exp_b/M-AUDIT-KIT.zh.md) 实测真实独立人工编写/审查工时 `M_AUDIT` 后，无论在 View A 或 View B 下，只要 **`R_AUDIT > 3/1`** 或 **`R_comp = (R_LOC + R_SPEC + R_AUDIT)/3 > 3/1`**，立即触发 `STOP-2`，摘除 `ΔΦ` 插件并只保留 Option B `D-Ledger`。
   - **百例临床盲锁门禁退役与 `M_AUDIT` 暂缓（2026-12-18）：** 原 `STOP-1`（要求先过 $N \ge 80\text{–}120$ 前瞻盲锁检验 $G_D$ 才能推广 `Φ`）已依 `AGENTS.md` 第三把尺子连同 `28-exp-d-preregistration-draft.zh.md` / `exp_d/` 一并退役（不对外宣称 `ΔΦ` 统计显著优于 `D-Ledger`）；`M_AUDIT` 维持 `PENDING_REAL_HUMAN_TIMING` 暂缓，Option B `D-Ledger` 作为日常基准主干继续可用。
3. **本阶段实测覆盖与未覆盖范围：**
   - 本报告基于已实跑通过的 `test_common_and_ledger.py`（`8/8`）、`run_exp_b2.py`（`36/36`，退出码 `0`）及 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md)（含 `discover` `14/14` 记录）；
   - 全套 `./lakew build && ./lakew test`、`run_wen4_all.mjs`、`cutover_verify.py --with-lean/--with-cargo` 依仓库验证尺度留待阶段末统一收口；双轨独立红队终审留待 [`36-dual-track-astra-audit.zh.md`](36-dual-track-astra-audit.zh.md)。
