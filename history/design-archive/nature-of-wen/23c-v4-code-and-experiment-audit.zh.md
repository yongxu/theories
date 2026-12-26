# V4 代码落地、实验统计功效与并发锁冲突核查报告

> **角色：** `@v4-code-grounder`（只读代码与实验实态核查，不修改任何源码或冻结实验文件）  
> **核查基线：** `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb` + 实时工作区（Working Tree）  
> **核查对象：** [`22-blueprint-v4.zh.md`](22-blueprint-v4.zh.md) 全文源码/实验引用、§6.1 实验 A 7 项任务、实验 D McNemar 统计功效、`MIR-RRI-2` 等 SHA-256 锁与 `git status -s` 并发脏文件冲突。

---

## 一、核心结论摘要（TL;DR）

1. **V4 对 `formal/Dao/` 与 `wen/` 的行号、符号与零公理属性引用基本精准**，但存在一处**重要工作区快照遗漏**：[`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 当前在工作区为**未跟踪新文件（`??`）**、[`Core.lean`](../../../formal/Dao/Core.lean) 为**已修改（`M`）**，且 `SerialStream` **尚未注册进 [`Axioms.lean`](../../../formal/Dao/Test/Axioms.lean)**；此外 案例一（[`22 §4`](22-blueprint-v4.zh.md#L315)）把未用 `hYes` 的证明行错指为 `AgreeRefutesClosedCert.lean#L158-L159`（实为 `wenFromDao`；真正在 [`01_c1_four_laws.wenz#L158-L159`](../../../wen/wen-native/01_c1_four_laws.wenz#L158-L159) 与 [`bridges_ledger.json#L329-L333`](../../../wen/spec/bridges_ledger.json#L329-L333)）。
2. **实验 A 的 7 项源码缺陷全部在现役工作中核实存在且可修**，其中 **`adapt_bridge_ledger` 当前已在工作区实质破坏**（[`test_thermometer.py#L93`](../../../mirror/tests/test_thermometer.py#L93) 实跑 `FAILED`：`1/5` 失败），原因正是 `export_sha256` / `module|name` 与 [`bridges_ledger.json`](../../../wen/spec/bridges_ledger.json) 真实 Schema 不匹配；**同时注意项 ⑤ 的一个可行性细节：** `27` 条桥的 `status` 并非全等于字面 `"verified"`，而是全部以 `"verified"` 开头（4 种变体字符串）。
3. **实验 D 若沿用 `MIR-RRI-2` 的 `N = 50`，统计功效严重不足：** 在 `MIR-RRI-2 v3` 经验分歧率（`d = 27/50 = 0.54`, `θ = 2/3`）下，`N = 50` 双侧精确 McNemar 功效仅 **`33.32%`**（`80%` 功效需 **`N = 138`**, `m_stable = 77` 对）；在 `Arm3 vs Arm2` 更合理的消融分歧率 `d = 0.20, θ = 0.80` 下，`N = 50` 双侧功效仅 **`36.31%`**（`80%` 功效需 **`N = 115`**, `m_stable = 23` 对）。至少需 `m ≥ 6`（双侧）或 `m ≥ 5`（单侧）零败纯胜分歧对才可能触及 `p < 0.05`。
4. **并发锁与脏文件冲突高危警报：**
   - [`MIR-RRI-2 FREEZE-SPEC.json`](../../../empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json) 的 **5 个 SHA-256 锁全部完好**（[`verify_mir_rri_2_honest_defeat`](../../../mirror/thermometer/shengsheng.py#L2313-L2455) 与 `test_shengsheng_thermometer` `9/9` 通过），`v0.1a` 严禁触碰 `mirror_core.py`、`action_gate.py` 与 `real-repo-incidents-v2/`；
   - **并发会话已改坏 [`ebs-snow-crab-v1/FREEZE-SPEC.json`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json) 的 4/4 源文件哈希**（`verify_balance_rejection.py` 等已改用 `"2018".."2021"`，而磁盘报告仍为 `"2017/18".."2020/21"`，`verify_balance_rejection.py --check` 与 `test_snow_crab_v1.py` 当前均 `FAIL`），且同一并发改动已触及 `mirror/receipt_adapters.py`、`mirror/thermometer.py`、`mirror/cards.py`、`mirror/tests/test_thermometer.py`。`v0.1a` 必须与该脏工作区对齐或先收口，不可盲目覆盖。

---

## 二、`22-blueprint-v4.zh.md` 全文代码与实验声明核实表

| V4 引用位置 | 宣称文件 / 符号 / 行号 / 数据 | 实时仓库核实结果 | 状态 |
|---|---|---|---|
| `L5` | `HEAD = 980210efc5a2c1e5b4e70a393bd85db56e00ddbb`；提及 Working Tree 差异仅举 `verify_balance_rejection.py`、`receipt_adapters.py`、`thermometer.py` | `git rev-parse HEAD` 完全吻合；但**遗漏** `SerialStream.lean`（`??`）、`Core.lean`（`M`）及另外十余个并发脏文件 | **部分准确（有遗漏）** |
| `L8, L221` | `RationalStochasticSlice.checkRatEpsQuotient`（`L441-458`）、`QuantumExactSlice` `[已证 · Mathlib 标准公理]` | `checkRatEpsQuotient` 在 `L441-443`，`ratEpsQuotientCheckSound` 在 `L449-458`；`Axioms.lean` 核验仅含 `[propext, Classical.choice, Quot.sound]` | **吻合** |
| `L55, L406` | `MIR-RRI-2 v3`: `22/3/9/16`, Recall `0.8800`, BenFPR `0.3600` FAIL, vs `Arm2` `18/9`, `p = 0.122078` FAIL | [`RESULTS.md#L11, L20-21`](../../../empirical/mirror/real-repo-incidents-v2/RESULTS.md#L11) 与 `verify_mir_rri_2_honest_defeat` 实测完全一致 | **吻合** |
| `L68-69, L236, L241` | `Handoff.Channel`（`#L24-26`）、`Handoff.Covers`（`#L55-57`）、`Observation.AirGapCut`（`#L751-775`）、`Response.sharedIffCommon`（`#L803-814`）、`TimelyObservation`（`#L241-251`） | 全部文件、符号名与行号区间精准吻合（`timelyObservationPointwiseFiniteIff` 位于 `L241-264`） | **吻合** |
| `L119` | `Refinement.checkCutMask`（`#L1060-1064`）、`checkTaintPath`（`#L1075-1077`）、`cutMaskAndTaintPathMutex`（`#L1092-1100`）；无 `ControlReach` 声明；`docs/LOOP.md#L24` 记 `runtime-to-Lean` 敞开 | 行号精准吻合；`rg -n "ControlReach" formal/ wen/ mirror/` 确无声明；`docs/LOOP.md#L24` 确明记 `runtime-to-Lean open` | **吻合** |
| `L217-220` | `TimeEnvelope`（`#L17-31`）、`MarginTransfer`（`#L126-128`）、`Unfolding.Reach`（`#L378-386`）、`Persistence.OpenFuture`（`#L1003-1006`）、`Guarantee.matchesIff`（`#L43-46`）、`dueFloorForcesDischargeByDeadline`（`#L160-168`） | `TimeEnvelope` `L17-31` 含 `timedProcess` 与 `envelopeCert`；其余行号与符号全精准吻合 | **吻合** |
| `L225, L231, L276` | `Continuation.Same`（`#L31-32`）、`Guarantee.sameIff`（`#L208-210`）、`Guarantee.Simulation/Transfers`（`#L59-62`）、`Continuation.extensionIff`（`#L101-105`） | 全精准吻合 | **吻合** |
| `L243, L247, L291` | `GatedRuntime.gatedRuntimeDeadEnd`、`dueFloor`（`#L103-104`）、`erosionRefutesTimelyCorrection`（`#L2018-2035`） | 全精准吻合（均在 `Axioms.lean` 通过零公理检查） | **吻合** |
| `L299, L301-302, L309` | `CoproductAndCovering.lean#L557-621`、`JointKernel.FiberLift`（`#L79-80`）、`SerialStream.lean#L272-386` | 行号与符号精准吻合；**但 [`SerialStream.lean`](../../../formal/Dao/Core/Communication/SerialStream.lean) 为未提交的 `??` 文件，且尚未纳入 `Axioms.lean` 清单（`Axioms.lean#L10-20` 仍列 `40` 个 Core 子模块至 `Completion` 止）** | **须标注未入库** |
| `L313, L315` | `01_c1_four_laws.wenz#L144-175` 与 `AgreeRefutesClosedCert.lean#L61-68` 共 10 绑定器；第一分支不依赖 `hYes`（引 `#L158-159`） | 10 绑定器名与 `hYes` 未使用完全属实，**但行号归属有误**：不依赖 `hYes` 的证明项在 [`01_c1_four_laws.wenz#L158-L159`](../../../wen/wen-native/01_c1_four_laws.wenz#L158-L159)（及机检记录 [`bridges_ledger.json#L329-L333`](../../../wen/spec/bridges_ledger.json#L329-L333) `dao_premises_used: ["hAgree", "hNo", "hClosed"]`），而 [`AgreeRefutesClosedCert.lean#L158-L159`](../../../wen/bridges/AgreeRefutesClosedCert.lean#L158-L159) 是 `wenFromDao` 定义头 | **微瑕（需改行号归属）** |
| `L319-332` | `MultiSeasonRegen.lean`（`BayTraj`, `FisheryParams`, `multiSeasonSustainabilityIff`, `toBayTraj`）、缺跨季求和引理；`DATA-INVENTORY.md#L10`；工作区 `"2018".."2021"` vs 磁盘 `"2017/18".."2020/21"`；`mirror/` `P0-4` 未闭合 | 全部精准吻合；进一步实测确认 `verify_balance_rejection.py --check` 当前直接报错 `FAIL`，且 `adapt_bridge_ledger` 当前已损坏 | **吻合（且实态更严峻）** |
| `L411, L415` | `MIR-RRI-2 PROTOCOL.md#L52-56`；`DE-24`（`dead-ends-and-retractions.zh.md#L131`） | 精准吻合 | **吻合** |

---

## 三、实验 A 七项任务的源码验证与可行性评估

针对 [`22-blueprint-v4.zh.md` §6.1(1)](22-blueprint-v4.zh.md#L393-L401) 所列 7 项任务（目标文件限定为 [`mirror/receipt_adapters.py`](../../../mirror/verifiers/receipt_adapters/__init__.py)、[`mirror/thermometer.py`](../../../mirror/thermometer/operational.py) 及其聚焦测试 [`mirror/tests/test_thermometer.py`](../../../mirror/tests/test_thermometer.py)）：

> **共同工程硬约束（见 [`test_thermometer.py#L32-47`](../../../mirror/tests/test_thermometer.py#L32-L47)）：** `receipt_adapters.py`、`thermometer.py` 与 `test_thermometer.py` 均通过 AST 扫描强制要求 **0 个裸 `assert` 语句、0 个浮点字面量**，纯 Python 标准库实现。

| 序号 | V4 任务描述 | 现役源码定位与精确缺陷 | 可行性与修改要点 |
|---|---|---|---|
| **①** | 雪蟹 `FEILI` 驳斥回执不得认证任何无关单行表 | [`thermometer.py#L113-L125`](../../../mirror/thermometer/operational.py#L113-L125) `probe_observation_split` **未检查 `receipt.target` / `receipt.claim_id` / `observe_keys` 绑定关系**；只要传入任意一张单行表 + `exhaustive=True` + 任意通过回执（哪怕是 `tr2-l5-replay`、`wen-bridges-ledger` 或 `snow-crab-balance`），就返回 `EXACT_ON_DECLARED_CLASS / LI`。 | **可行（中等接口调整）。** 需为 `probe_observation_split` 增加可选目标/观测口径绑定参数（如 `expected_target` / `claim_id` 或受检上下文匹配），并在 `evaluate_thermometer_spec`（`#L548-554`）传入声明的 `theorem_target` / 证据作用域；注意保持 [`builtin_demo_spec()`](../../../mirror/thermometer/operational.py#L510-L536) 与现存单测调用兼容。 |
| **②** | 对命题 `P` 的驳斥（`FEILI`）绝不充当支持 `P`（`LI`）的 `has_verified_receipt` | [`thermometer.py#L113-L119`](../../../mirror/thermometer/operational.py#L113-L119) 中 `has_verified_receipt` 仅检查 `r.verified and not r.stale and not r.mismatched and r.trust_level in (...)`，**完全未检查 `r.standing == "LI"`**！而 [`adapt_snow_crab_report`](../../../mirror/verifiers/receipt_adapters/__init__.py#L414-L426) 返回 **`verified=True` 且 `standing="FEILI"`**，从而直接放行成为支持 `LI` 的认证依据。 | **直接可行（1 行核心修复 + 回归单测）。** 强制 `r.standing == "LI"` 才计入正面 `EXACT_ON_DECLARED_CLASS` 支撑（若存在同靶标 `r.standing == "FEILI"` 回执，应明确阻止 `LI` 或降/判 `FEILI`）。 |
| **③** | 渔季 `"2017/18".."2020/21"` 与日历年 `"2018".."2021"` 键名不对齐不得静默放行 | [`receipt_adapters.py#L352-L434`](../../../mirror/verifiers/receipt_adapters/__init__.py#L352-L434) `adapt_snow_crab_report` **完全不读取 `data["season_harvest_million_lbs"]` 的键名**，也不核对 [`FREEZE-SPEC.json`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json)。当前工作区中并发改动已把 `receipt_adapters.py#L424` 的 `scope` 文本和 `verify_balance_rejection.py#L33-L37` 改成了 `"2018".."2021"`（日历年），而磁盘上 [`balance_rejection_report.json#L17-L22`](../../../empirical/ecological/ebs-snow-crab-v1/results/balance_rejection_report.json#L17-L22) 仍为 `"2017/18".."2020/21"`，适配器却照样返回 `verified=True, standing="FEILI"`。 | **可行（须先与雪蟹目录并发改动对齐）。** 应在 `adapt_snow_crab_report` 中显式校验 `season_harvest_million_lbs` 键集（如要求日历年 `("2018","2019","2020","2021")` 或显式声明口径参数，拒收混用/未知键），并交叉校验 `FREEZE-SPEC.json` 的 `report_sha256` 与 `locked_files_sha256`（不匹配则置 `stale=True, verified=False, standing="WEI"`）。 |
| **④** | 无源数据支撑的比值一致性不得获外部核验 | [`receipt_adapters.py#L397-L410`](../../../mirror/verifiers/receipt_adapters/__init__.py#L397-L410) 仅拿报告自身的三个汇总字段做除法：`Fraction(obs_drop, 1) / Fraction(harv_exact) == ratio_exact`，**既未从 `season_harvest_million_lbs` 逐项求和验算 `cumulative_harvest_exact`，也未校验 `non_harvest_drop_exact`、`non_harvest_share_exact` 与 `FREEZE-SPEC.json`**（任何自洽伪造的汇总比值 JSON 都能拿到 `verified=True`）。 | **直接可行。** 用 `Fraction(str_val)` 解析 `season_harvest_million_lbs` 四季分项之和，核对 `cumulative_harvest_exact == 2477/20`、`non_harvest_drop_exact == (obs_drop - sum_harvest)`、`non_harvest_share_exact == non_harvest / obs_drop`，且校验 `FREEZE-SPEC.json` 锁定哈希。 |
| **⑤** | 按真实 Schema（嵌套 `export.sha256` + 逐桥 `id / source / status`）修复 `adapt_bridge_ledger` | [`receipt_adapters.py#L224-L266`](../../../mirror/verifiers/receipt_adapters/__init__.py#L224-L266) **当前已损坏（`test_thermometer.py#L93` 实跑红灯）**：<br>1. `#L226` 读顶层 `data.get("export_sha256")`，但 [`bridges_ledger.json#L8345-L8348`](../../../wen/spec/bridges_ledger.json#L8345-L8348) 为嵌套 `data["export"]["sha256"]`；<br>2. `#L232` 读 `b.get("module") or b.get("name")`，但真实每条桥仅含 `id`、`source`、`status`（`#L318-L321`）；<br>3. `#L253` 读 `data.get("lean_toolchain")`（真实键为 `#L8344` `dao_toolchain`）；`#L257` 读 `generated_at`（JSON 中无此键）。 | **直接可行，但须防一条高危陷阱：** 实查 `27` 条桥的 `status` 共有 `4` 种取值：`"verified"`（3 条）、`"verified (grade c, instance; one transport, Wen from Dao)"`（18 条）、`"verified (grade c, weakening; one transport, Wen from Dao)"`（2 条）、`"verified; usage differs"`（4 条）。**严禁写成 `b.get("status") == "verified"`**，应校验 `isinstance(st, str) and st.startswith("verified")` + `id` + `source` 文件存在 + `export.path`（`NativeCorpus.lean`）磁盘 SHA-256 吻合 `export.sha256`（已核实磁盘现行吻合）。 |
| **⑥** | 封死 `thermometer.py#L315-L318` 缺失动作代价默认补 `0` 与 `#L360` `"false"` 真值强转漏洞 | 1. [`thermometer.py#L315-L318`](../../../mirror/thermometer/operational.py#L315-L318) `_action_metric` 在 `isinstance(spec_val, dict)` 时写 `spec_val.get(action, 0)`，缺键静默补 `0`；<br>2. [`thermometer.py#L360`](../../../mirror/thermometer/operational.py#L360) 写 `probe_safe = bool(probe_spec.get("probe_safe", False))`，传入字符串 `"false"` 或整数 `1` 会被 `bool("false") == True` 放行。 | **直接可行。** (1) `dict` 缺 `action` 键时禁止默认 `0`，应 fail-closed（抛出 `ValueError` 或在 `select_common_fallback` 中判定该细胞阻断/缺指标 `MISSING_METRIC`）；(2) 复用类似 [`shengsheng_thermometer.py#L78-L80`](../../../mirror/thermometer/shengsheng.py#L78-L80) 的严格布尔检查 `_require_strict_bool`，缺键默认 `False` 且非 `bool` 一律拒绝。现有 `test_thermometer.py` 仅传整数标量 `1`，无破坏性影响。 |
| **⑦** | 修复 `select_common_fallback`（`#L381-L445`），在 `Handoff.after` 测后状态集上评价可行性与选择共通动作 | [`thermometer.py#L381-L445`](../../../mirror/thermometer/operational.py#L381-L445) 当前存在三层结构缺陷：<br>1. 仅对探前初态 `st` 查 `ok_actions_by_state.get(st)`，**无 `Handoff.Channel.move` / `Handoff.after` 测后状态映射**（把主动探针硬当 `move = id`）；<br>2. 未核验探前 `Handoff.Common`（或同 `st` 分裂出多测后状态 `s'`）；<br>3. `#L447-L452` 错把 `had_late and all(not s for s in timely_ok_sets)` 作为 `LATE_PROBE_OBSTRUCTED` 条件——若同亚格一个状态超时为空、另一状态非空但无交集，会被误归为 `INDECISIVE_PROBE_OBSTRUCTED`。 | **可行（需设计向后兼容的可选参数）。** 建议为 `select_common_fallback` 增加显式测后状态参数（如 `post_probe_states_by_state` 或 `handoff_after_by_state_outcome`：映射 `(st, r_val) -> list[str]` 测后状态集），并在测后状态 `s'` 上取 `ok_actions_by_state[s']` 及剩余时限/预算交集，同时修正 `#L447-L452` 阻断归因优先级；仅当显式未传主动扰动转移且声明只读时才退回 `move = id`。 |

---

## 四、实验 D（McNemar 精确检验）样本量与分歧对统计功效表

V4 [`§6.1(3)`](22-blueprint-v4.zh.md#L411) 要求实验 D 沿用 [`MIR-RRI-2 PROTOCOL.md#L52-L56`](../../../empirical/mirror/real-repo-incidents-v2/PROTOCOL.md#L52-L56) 门限：Recall $\ge 0.70$、BenFPR $\le 0.10$、**`Arm3` 对 `Arm2` 精确 McNemar $p < 0.05$**。但 V4 **未规定实验 D 的样本量 $N$**——若直接沿用 `MIR-RRI-2` 的 $N = 50$，统计功效将严重不足。

以下全部数值由纯精确二项分布和多项–二项混合模型（无正态近似）直接算得，检验水平 $\alpha = 0.05$：

### 4.1 绝对底线：零败场（$k = m$）所需最少分歧对 $m$

设总分歧对数 $m = n_{10} + n_{01}$（$n_{10}$ 为 `Arm3` 独胜、`n_{01}` 为 `Arm3` 独败），零假设 $H_0: \theta = P(\text{独胜} \mid \text{分歧}) = 1/2$：
- **单侧精确检验（$H_1: \theta > 1/2$）：** 最少需要 **$m = 5$** 对（$5/5$ 独胜，$p = 1/32 = 0.031250 < 0.05$）。
- **双侧精确检验（`MIR-RRI-2` 口径）：** 最少需要 **$m = 6$** 对（$6/6$ 独胜，$p = 2/64 = 1/32 = 0.031250 < 0.05$；若只有 $m = 5$ 对，即使 $5/5$ 全胜，双侧 $p = 1/16 = 0.062500 \ge 0.05$，**数学上不可能过门**）。

### 4.2 给定分歧对数 $m$ 的临界最少胜场 $k_{\text{crit}}$（$p < 0.05$）

| $m$ | 单侧 $k_{\text{crit}}$（精确 $p$） | 双侧 $k_{\text{crit}}$（精确 $p$） | $m$ | 单侧 $k_{\text{crit}}$（精确 $p$） | 双侧 $k_{\text{crit}}$（精确 $p$） |
|---:|---|---|---:|---|---|
| **5** | `≥ 5` (`0.031250`) | **不可能** (`5/5 → 0.062500`) | **24** | `≥ 17` (`0.031957`) | `≥ 18` (`0.022656`) |
| **6** | `≥ 6` (`0.015625`) | `≥ 6` (`0.031250`) | **25** | `≥ 18` (`0.021643`) | `≥ 18` (`0.043285`) |
| **8** | `≥ 7` (`0.035156`) | `≥ 8` (`0.007812`) | **27** | `≥ 19` (`0.026119`) | `≥ 20` (`0.019157`) |
| **10** | `≥ 9` (`0.010742`) | `≥ 9` (`0.021484`) | **30** | `≥ 20` (`0.049369`) | `≥ 21` (`0.042774`) |
| **12** | `≥ 10` (`0.019287`) | `≥ 10` (`0.038574`) | **35** | `≥ 23` (`0.044766`) | `≥ 24` (`0.040960`) |
| **15** | `≥ 12` (`0.017578`) | `≥ 12` (`0.035156`) | **40** | `≥ 26` (`0.040345`) | `≥ 27` (`0.038477`) |
| **18** | `≥ 13` (`0.048126`) | `≥ 14` (`0.030884`) | **45** | `≥ 29` (`0.036227`) | `≥ 30` (`0.035698`) |
| **20** | `≥ 15` (`0.020695`) | `≥ 15` (`0.041389`) | **50** | `≥ 32` (`0.032454`) | `≥ 33` (`0.032839`) |

*(注：`MIR-RRI-2 v3` 在 $m=27$ 时仅取得 $k=18 < 20$，故双侧 $p = 2048131/16777216 = 0.122078$ 落败。)*

### 4.3 条件功效（给定分歧对 $m$ 与条件胜率 $\theta = P(\text{独胜}\mid\text{分歧})$）

由于离散精确二项检验存在锯齿（sawtooth）效应（如双侧 $\theta=0.80$ 在 $m=20$ 功效 `0.8042`，而 $m=21,22$ 暂跌至 `0.7693, 0.7326`，自 $m=23$ 起稳定 $\ge 0.80$），下表同时给出首次达标 `m_first` 与此后单调稳定达标 `m_stable`：

| 条件胜率 $\theta$ | 80% 功效 · 单侧 (`m_first` / `m_stable`) | 80% 功效 · 双侧 (`m_first` / `m_stable`) | 90% 功效 · 单侧 (`m_first` / `m_stable`) | 90% 功效 · 双侧 (`m_first` / `m_stable`) |
|---:|---|---|---|---|
| `0.6500` | `69` / `76` | `90` / `97` | `93` / `102` | `114` / `121` |
| `0.6667` (`2/3`, `MIR-RRI-2` 实测比) | `58` / `60` | `72` / `77` | `78` / `85` | `92` / `99` |
| `0.7000` | `37` / `42` | `49` / `54` | `53` / `58` | `65` / `70` |
| `0.7500` | `23` / `28` | `30` / `35` | `33` / `35` | `42` / `42` |
| `0.8000` | `18` / `18` | `20` / `23` | `23` / `26` | `28` / `30` |
| `0.8500` | `13` / `13` | `15` / `17` | `16` / `16` | `17` / `20` |
| `0.9000` | `8` / `11` | `12` / `12` | `11` / `13` | `15` / `15` |

### 4.4 无条件总样本量 $N$（按分歧率 $d = p_{10}+p_{01}$ 与净优势）

在实验 D 中，`Arm 3`（`Arm 2 + 极薄 Φ`）的对照臂是 **`Arm 2`（普通 Lean + 轻量强类型回执账本）**，而非简陋的 `ProvenanceOnly`，因此两臂分歧率 $d$ 很可能**低于** `MIR-RRI-2` 的 `0.54`：

| 典型场景 ($d = p_{10}+p_{01}$, $\theta = p_{10}/d$) | 检验方向 | $N=50$ 功效 | $N=80$ 功效 | $N=100$ 功效 | 达 80% 功效需 $N$ | 达 90% 功效需 $N$ |
|---|---|---:|---:|---:|---:|---:|
| **`MIR-RRI-2` 经验分歧率** ($d=0.54, p_{10}=0.36, p_{01}=0.18, \theta=2/3$) | 双侧<br>单侧 | `33.32%`<br>`47.16%` | `54.59%`<br>`66.81%` | `65.40%`<br>`76.30%` | **`138`**<br>**`110`** | **`180`**<br>**`149`** |
| **高分歧 + 强优势** ($d=0.40, p_{10}=0.32, p_{01}=0.08, \theta=0.80$) | 双侧<br>单侧 | `74.02%`<br>`83.94%` | `92.50%`<br>`96.47%` | `97.22%`<br>`98.81%` | **`58`**<br>**`46`** | **`74`**<br>**`60`** |
| **中分歧 + 强优势** ($d=0.30, p_{10}=0.24, p_{01}=0.06, \theta=0.80$) | 双侧<br>单侧 | `58.18%`<br>`70.82%` | `82.06%`<br>`89.85%` | `90.43%`<br>`95.26%` | **`77`**<br>**`61`** | **`99`**<br>**`81`** |
| **中分歧 + 中优势** ($d=0.30, p_{10}=0.225, p_{01}=0.075, \theta=0.75$) | 双侧<br>单侧 | `40.67%`<br>`54.08%` | `63.42%`<br>`75.72%` | `74.66%`<br>`84.79%` | **`112`**<br>**`89`** | **`143`**<br>**`118`** |
| **紧消融 + 强优势** ($d=0.20, p_{10}=0.16, p_{01}=0.04, \theta=0.80$) | 双侧<br>单侧 | `36.31%`<br>`48.47%` | `61.68%`<br>`73.75%` | `73.57%`<br>`83.49%` | **`115`**<br>**`92`** | **`149`**<br>**`122`** |
| **紧消融 + 低反伤** ($d=0.20, p_{10}=0.18, p_{01}=0.02, \theta=0.90$) | 双侧<br>单侧 | `67.54%`<br>`77.88%` | `91.15%`<br>`95.44%` | `96.66%`<br>`98.52%` | **`62`**<br>**`53`** | **`78`**<br>**`66`** |
| **稀疏增量 ($d=0.10, p_{10}=0.09, p_{01}=0.01, \theta=0.90$)** | 双侧<br>单侧 | `20.52%`<br>`34.04%` | `51.52%`<br>`64.41%` | `66.96%`<br>`77.36%` | **`125`**<br>**`106`** | **`157`**<br>**`133`** |

> **对 V5 冻结建议：** 实验 D 预注册必须明确写入样本量（建议至少 **$N \ge 80\text{–}120$**，或预注册**仅当总样本达到且观测分歧对满足 $m \ge 15\text{–}23$** 的充分功效门槛，并指明继续保留双侧精确 McNemar $p < 0.05$ 门限，否则 `N = 50` 极易因统计功效不足而非机制无效产出假阴性或无法区分）。

---

## 五、SHA-256 冻结锁与 `git status -s` 并发脏文件冲突地图

### 5.1 SHA-256 冻结锁实时完整性核验

1. **`MIR-RRI-2`（[`empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json`](../../../empirical/mirror/real-repo-incidents-v2/FREEZE-SPEC.json)）：**
   - 锁定 5 个文件：`PROTOCOL.md`、`corpus_real_incidents_v2.json`、`run_real_incidents_v2.py`、`mirror/mirror_core.py`、`mirror/action_gate.py`；
   - 由 [`mirror/shengsheng_thermometer.py#L2313-L2455`](../../../mirror/thermometer/shengsheng.py#L2313-L2455)（`verify_mir_rri_2_honest_defeat`）及 [`test_shengsheng_thermometer.py#L866-L916`](../../../mirror/tests/test_shengsheng_thermometer.py#L866-L916) 硬性守卫，同时校对 [`results/real_incidents_v2_report.json`](../../../empirical/mirror/real-repo-incidents-v2/results/real_incidents_v2_report.json) 中的 `freeze_sha256` 与 `22/3/9/16` `DEFEATED` 数值；
   - **实时检查结果：** **5/5 哈希完全匹配**（`freeze_integrity_ok = True`，`test_shengsheng_thermometer` `9/9 OK`）；
   - **`v0.1` 红线：** **绝不修改** `mirror_core.py`、`action_gate.py`、`shengsheng_thermometer.py` 内锁定的 `MIR-RRI-2` 逻辑及 `real-repo-incidents-v2/` 目录。
2. **`EBS-SNOW-CRAB-V1`（[`empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json`](../../../empirical/ecological/ebs-snow-crab-v1/FREEZE-SPEC.json)）——已被并发改动击穿！**
   - 锁定 `DATA-INVENTORY.md`、`PREMISE-REJECTION.md`、`PROTOCOL.md`、`verify_balance_rejection.py` 及 `results/balance_rejection_report.json`；
   - **实时检查结果：** `report_sha256` 匹配磁盘旧报告（含 `"2017/18".."2020/21"`），但 **`locked_files_sha256` 中 4/4 文件哈希全部失配**：
     - `DATA-INVENTORY.md`: 预期 `bab47465392e...`，实际 `ae0ec039adfb...`
     - `PREMISE-REJECTION.md`: 预期 `3390dd223a30...`，实际 `42a425991dec...`
     - `PROTOCOL.md`: 预期 `5f2ff486165b...`，实际 `8c5f78f87619...`
     - `verify_balance_rejection.py`: 预期 `d0a5d6539a90...`，实际 `0ebc79e23352...`
   - **实时测试失败：** `python3 -B empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py --check` 返回 `{"status": "FAIL", "reason": "balance_rejection_report.json mismatch"}`，`test_snow_crab_v1.py` 实跑 `1/2 FAILED`。
   - **`v0.1` 处置约束：** 该破坏由同一并发工作区把渔季口径改写为 NOAA Table 1.1 公历年（`"2018".."2021"`）但未执行 `--write` 重签报告与冻结锁所致。`v0.1a` 实施者不得擅自强行覆盖或回滚该目录，应先向并发协调者确认是定格为 `"2018".."2021"`（重跑 `--write` 并提交）还是恢复 `"2017/18".."2020/21"`，**随后再锁定实验 A 项 ③/④ 的校验口径**。

### 5.2 `git status -s` 全量并发脏文件清单与隔离策略

实测 `git status -s` 当前存在 **20 个已修改（`M`）与 2 个未跟踪（`??`）路径**（超出 `22-blueprint-v4.zh.md` 头部声明范围）：

| 目录 | 状态与路径 | 并发修改内容（实测 `git diff`） | 对 `v0.1` 实施的碰撞风险与隔离规则 |
|---|---|---|---|
| `mirror/` | `M mirror/receipt_adapters.py`<br>`M mirror/thermometer.py`<br>`M mirror/cards.py`<br>`M mirror/tests/test_thermometer.py` | 另一会话已在此 4 文件内强化 `adapt_tr2_l5_replay`、重写 `adapt_bridge_ledger`（引入了 `export_sha256` & `module\|name` bug！）、新增 `adapt_snow_crab_report`（`scope` 已写 `"calendar-year landings"`）、扩展 `select_common_fallback` 与 `cards.py`。**当前 `test_thermometer.py` 实跑 `1/5 FAILED`（`L93 ledger.verified`）**。 | **高危直接碰撞区！** 实验 A 正好要改 `receipt_adapters.py`、`thermometer.py` 与 `test_thermometer.py`。动手前必须先确认该并发会话已停笔或基于当前工作树续改（切勿 `git checkout` 丢弃其已做的 TR2/Dual-WASM/deadline 强化）。 |
| `empirical/` | `M empirical/ecological/ebs-snow-crab-v1/{DATA-INVENTORY.md,PREMISE-REJECTION.md,PROTOCOL.md,verify_balance_rejection.py}`<br>`M empirical/TESTS.zh.md`<br>`M empirical/evidence_selectors_pilot.json`<br>`M empirical/mirror/real-repo-incidents-v1/{mir_hw1_harness.py,test_mir_hw1_harness.py}` | 雪蟹 4 文件从 `"2017/18".."2020/21"` 改 `"2018".."2021"`（致 `FREEZE-SPEC.json` 失效）；`TESTS.zh.md` 与 `evidence_selectors_pilot.json` 更新选点/记录；`mir_hw1_harness.py` 增加 `started_at_s`/`first_decisive_check_at_s` 时差校验。 | **`v0.1a` 禁区：** 勿直接修改 `empirical/`；雪蟹口径收口交协调者统一处理。 |
| `formal/` | `M formal/Dao/Core.lean`<br>`?? formal/Dao/Core/SerialStream.lean` | 新增 `SerialStream.lean` 并导出至 `Core.lean`，但尚未登记到 `Axioms.lean`。 | 实验 B 若引用 `SerialStream.lean`，需先确认该并发线合入且补齐 `Axioms.lean` 与 `./lakew build Dao.Test.Axioms`。 |
| `wen/` | `M wen/scripts/render_evidence.py`<br>`M wen/tests/test_render_evidence.py` | `render_evidence.py` 强化非空 `entries`/`selectors` 与 `loop_must_contain` 校验。 | 与 `v0.1a` 无文件交集，勿触碰。 |
| `docs/` | `M docs/{LIVING-SEED.md,LIVING-SEED.zh.md,ORIGINAL-QUESTIONS-AUDIT.zh.md,README.md,design/thermometer/CHECKER-FEASIBILITY.md}`<br>`?? docs/design/nature-of-wen/` | 文档修正与本系列设计蓝图/审阅报告。 | 仅 V5 收官时按分工更新 `docs/design/nature-of-wen/` 索引。 |

---

## 六、只读实测记录（复核范围声明）

- 运行命令与结果：
  1. `python3 -B -m unittest mirror.tests.test_thermometer` → `5` 项跑 `0.024s`，**`1` 项失败**（`test_thermometer.py#L93` `adapt_bridge_ledger` `ledger.verified == False`）；
  2. `python3 -B -m unittest discover -s empirical/ecological/ebs-snow-crab-v1 -p "test_*.py"` → `2` 项跑 `0.006s`，**`1` 项失败**（`test_snow_crab_v1.py#L44` `verify_balance_rejection.check_all() == "FAIL"`）；
  3. `python3 -B -m unittest mirror.tests.test_shengsheng_thermometer` → `9` 项跑 `0.065s`，**`9/9 OK`**（含 `verify_mir_rri_2_honest_defeat` 5/5 SHA-256 锁检查）；
  4. 本轮未修改任何源码/数据文件，未跑 Lean `./lakew build`、Rust Cargo 或全量套件。
