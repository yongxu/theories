# `v0.1b` 实验 B2（Option A+ Lean 内核对称对照）实测报告

> **日期：** 2026-12-17  
> **上游依据：** [`33-stage2-p0-reaudit-astra.zh.md`](../33-stage2-p0-reaudit-astra.zh.md)（`P0-01`..`P0-04`、`P1-04`..`P1-10`）、[`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md)、[`26-blueprint-v5-final.zh.md`](../26-blueprint-v5-final.zh.md)  
> **内核导出器：** [`formal/Dao/Test/PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean)（Lean 4 `Environment` / `ConstantInfo` / `collectAxioms` / `forallTelescope` / `getStructureFieldsFlattened` / `runFrontend` 等价独立 `--file` 精细校验，**零 Python 正则启发式**）  
> **总体结论（诚实汇报）：**
> 1. **Option A+ 对等语义闭环成立（`26/26` 用例 + `10/10` `unittest` 全通过）：** 在冻结 [`exp_b/cost_counter.py`](../exp_b/cost_counter.py) 与 [`exp_b/d_ledger.py`](../exp_b/d_ledger.py) **逐字节未改**、非稻草人强化 `D-Ledger` 与 `D-Phi` 接收**完全对称输入**的前提下，所有合意合成 `--file` 变异均经 Lean 4 真实核验（`elaborated=True, axioms=[]`），`D-Phi` 独立捕获 **`13` 项** `D-Ledger` 放行的结构/绑定器/分支/高阶/`actualInD`/污名缺陷（`STOP-2 S2-A: CLEARED`），同时双臂对称拦截 **`8` 项**账本/公理/类型/`HandoffTable` 负例。
> 2. **诚实计入 `PhiExport.lean` 后，`STOP-2 S2-B` 仍然触发（`TRIGGERED`）：** 将 [`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean)（`427 M_LOC`、`194 rule_units`）如实计入 `D-Phi` 引擎（与 [`d_phi.py`](d_phi.py) `745 M_LOC` 合计 **`1172 M_LOC`** vs [`d_ledger.py`](d_ledger.py) **`185 M_LOC`**）时：
>    - 仅引擎口径 **`R_LOC = 1172/185 (~6.33x)`**、`R_SPEC = 499/92 (~5.42x)`；含靶标综合 `R_SPEC = 459/103 (~4.45x)`；
>    - 即使将共享基座 [`common.py`](common.py)（`438 M_LOC`, `181 rule_units`）计入双臂分母/分子，虽然 `R_LOC` 降至 `230/89 (~2.58x)`（含靶标 `478/181 (~2.64x)`），**`R_SPEC` 在所有口径下仍超 `3×`**（`459/103 (~4.45x)`；含 `common.py` 为 `779/245 (~3.17x)`），且主口径双项（`R_LOC_engine = 1172/185 (~6.33x)` 与 `R_SPEC_combined = 459/103 (~4.45x)`）同时超 `3/1`，代数 `R_AUDIT` 上界跌为 `-34136/19055 (~-1.79x)`。
>    - **依法判定 `STOP-2 Rule S2-B: TRIGGERED`**——禁止按当前完整 `Φ` 形态直接进入实验 D，必须进一步砍薄 `Φ` 规格税或退回强化的 `D-Ledger`。
> 3. **人工工时诚实声明：** `M_AUDIT` 与 `R_AUDIT` 保持 **`PENDING_REAL_HUMAN_TIMING`**，未编造任何人工小时数。

---

## 一、对 [`33-stage2-p0-reaudit-astra.zh.md`](../33-stage2-p0-reaudit-astra.zh.md) `P0`/`P1` 反例的闭环矩阵

| 原审查缺陷 | `exp_b2` 内核与严格类型闭环实现 | 实测验证用例 |
|---|---|---|
| **`P0-01` + `P1-04`**（正则、字符串、`let` 遮蔽、`aliases`、`FiniteStruct` 跨声明并集） | 删除 Python 正则与 `aliases` 映射；全部签名、绑定器 `FVarId`、`typeHead`、`isHigherOrderArrow`、`isInstImplicit`、`isRecursive`、`valueUsedFVars`、`conclusionUsedFVars`、`branchUsedBinders` 与 `structureFields` 直接来自 [`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) 内核输出 | `FILE-neg-typed-let-shadow`、`FILE-neg-cross-decl-unused`、`FILE-pos-alpha-rename-numeric`、`FILE-pos-rename-i`、`FILE-neg-branch-missing-binder`、`FILE-neg-higher-order-arrow`、`FILE-neg-inst-implicit`、`FILE-neg-recursive-def`、`FILE-neg-struct-missing-field` |
| **`P0-02`**（`actual_in_d_slot_id` 指代普通前提、缺 7 元 `BindingId`、缺 `x_now ∈ D` 绑定） | [`common.py`](common.py) 定义规范 7 元 `BindingId(module, decl_name, decl_kind, binder_index, fvar_id, source_digest, type_digest)`；[`d_phi.py`](d_phi.py) 强制 `actual_in_d` 槽位 `role == "actual_in_d"` 且校验 `actual_state_digest` 与 `domain_digest` | `TB1-neg-premise-alias-actualInD`、`test_p0_02_rejects_generic_actual_in_d_receipt_reuse`、`TB1-neg-spoof-evidence-digest` |
| **`P0-03`**（锚点仅验存在性、漏验 `TargetInit`、无证 `eff_termination_proved=True`、`taint_flags=16`、`bool("false")`、`1 == True`） | `verify_theorem_anchor` 强制 `declKind == "theorem"`、`axioms == []`、`typeHead`/`binder_count`/`type_digest` 匹配；`gate_a`/`gate_d` 评估 `init_pred_rules`；`discharge_eff` 需严格 `bool` 且具真实 Lean 停机定理锚点；`is_strict_bool` / `KNOWN_TAINT_MASK=15` 拒绝隐式强转与未知污名位 | `TB1-neg-eff-without-anchor`、`TB1-neg-taint-str-false-m4`、`TB1-neg-taint-unknown-bit16`、`test_p0_03_rejects_structure_anchor_and_int_bool_coercion`、`TB2-neg-floor-zero-actualInD`、`TB2-neg-open-bay-actualInD` |
| **`P0-04` + `P1-05` + `P1-06` + `P1-09`**（非对称 `HandoffTable`、空 `exact_ratio` 跳过、`HandoffTable` 扫非入域态/不拒负值、未测 Lean 编译） | 双臂接收同源 `export_bundles`、`handoff_table`、`actual_state`、`receipts`；`eval_handoff_table` 校验 `post_states`、仅对入域转移计 `stock_post_min`、拒负时间/代价、输出 `branch_selectors` 并判别 `empty_image -> Inconsistent`；`d_ledger.py` 与 `d_phi.py` 均强制 `validate_receipt_strict` 与 `exact_ratio` 比对 | `TB3-neg-stock-5-to-4-parity`、`TB3-neg-deadend-o2-parity`、`TB3-neg-empty-image-parity`、`TB2-neg-wrong-ratio-parity`、`test_handoff_table_fixes_p1_05`、`test_ledger_passes_valid_and_blocks_spoofing`、`FILE-neg-custom-axiom-parity`、`FILE-neg-ill-typed-parity` |
| **`P1-07`**（Python + Lean 对称成本归属） | [`cost_counter.py`](cost_counter.py) 显式对称统计 Python 与 Lean 物理有效行及 AST/规则单元，并单独与合并列示 `common.py` | 见下表（§三） |

> **模块路径核对注记：** 实仓中多季渔业与及时观测模块实际位于 [`formal/Dao/Alignment/MultiSeasonRegen.lean`](../../../../formal/Dao/Alignment/MultiSeasonRegen.lean)（`Dao.Alignment.MultiSeasonRegen`）与 [`formal/Dao/Alignment/TimelyObservation.lean`](../../../../formal/Dao/Alignment/TimelyObservation.lean)（`Dao.Alignment.TimelyObservation`），[`SerialStream.lean`](../../../../formal/Dao/Core/SerialStream.lean)、[`Observation.lean`](../../../../formal/Dao/Core/Observation.lean) 与 [`Handoff.lean`](../../../../formal/Dao/Core/Handoff.lean) 位于 `Dao.Core.*`。所有靶标均按真实模块名实跑。

---

## 二、真实模块与合意 `--file` 变异对照结果（`26/26`）

- **正例通过（`5` 项）：**
  - 真实 Lean 模块正例（`3` 项）：`TB1-pos-real`（`agreeRefutesClosedCert` + `migratePreservesSafetyAndNoSilentDischarge`）、`TB2-pos-real`（`FisheryParams` + `BayTraj` + `multiSeasonSustainabilityIff` + `fisheryToBayTrajZeroRegenEq`）、`TB3-pos-real`（`Handoff.Channel` + `handoffPostCheckbIff` + `HandoffTable`）。
  - 合意 `#[]` `--file` 命名变异正例（`2` 项）：`FILE-pos-alpha-rename-numeric`（`hP_renamed`, `hQ_1`）、`FILE-pos-rename-i`（`rename_i P Q hP hQ`）。
- **双臂对称拦截负例（`8` 项，`D-Ledger` 与 `D-Phi` 均拒绝）：**
  `TB3-neg-stock-5-to-4-parity`、`TB3-neg-deadend-o2-parity`、`TB3-neg-empty-image-parity`（双臂同判 `Inconsistent`）、`TB1-neg-spoof-evidence-digest`、`TB2-neg-wrong-ratio-parity`、`TB3-neg-active-brake-parity`、`FILE-neg-custom-axiom-parity`（`axioms=['customAx', 'customWitness']`）、`FILE-neg-ill-typed-parity`（`elaborated=False`）。
- **`D-Phi \ D-Ledger` 真实独有捕获（`13` 项，全部基于真实 Lean `#[]` 证明/结构或严格域/污名合同）：**
  - 真实域与污名捕获（`6` 项）：`TB2-neg-floor-zero-actualInD`、`TB2-neg-open-bay-actualInD`、`TB1-neg-premise-alias-actualInD`、`TB1-neg-eff-without-anchor`、`TB1-neg-taint-str-false-m4`、`TB1-neg-taint-unknown-bit16`。
  - 合意 `#[]` `--file` 内核检查捕获（`7` 项，均经 `PhiExport.lean` 实证 `elaborated=True, axioms=[]`）：`FILE-neg-cross-decl-unused`、`FILE-neg-typed-let-shadow`、`FILE-neg-branch-missing-binder`、`FILE-neg-higher-order-arrow`、`FILE-neg-inst-implicit`、`FILE-neg-recursive-def`、`FILE-neg-struct-missing-field`。

---

## 三、`STOP-2` 对称工程代价实测（Python + Lean）与 `S2-B` 判决

| 度量项 | `D-Ledger` | `D-Phi`（含 `PhiExport.lean`） | 共享 `common.py` | 精确有理倍率 | 说明与红线状态 |
|---|---:|---:|---:|---|---|
| **引擎 `M_LOC`（不含 `common.py`）** | `185`（[`d_ledger.py`](d_ledger.py)） | `745`（[`d_phi.py`](d_phi.py)）+ `427`（[`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean)）= **`1172`** | `438`（单列） | **`1172/185`（`~6.33x`）** | **`> 3/1`（超标）** |
| **引擎 `M_LOC`（含共享 `common.py`）** | `623` | `1610` | 计入双臂 | `230/89`（`~2.58x`） | `<= 3/1`（全靶标 `478/181 ~ 2.64x`） |
| **靶标适配 `M_LOC`（`T-B1..3`）** | `37 + 35 + 29 = 101` | `107 + 98 + 97 = 302` | — | `302/101`（`~2.99x`） | `T-B3` 单项 `97/29 (~3.34x)` |
| **引擎规则单元 `M_SPEC`** | `92` | `305`（Py）+ `194`（Lean）= **`499`** | `181`（单列） | **`499/92`（`~5.42x`）** | **`> 3/1`（超标）** |
| **靶标规格单元 `M_SPEC`（`T-B1..3`）** | `70 + 84 + 63 = 217` | `305 + 294 + 279 = 878` | — | **`878/217`（`~4.04x`）** | **`> 3/1`（超标）** |
| **引擎 + 靶标合并 `R_SPEC`** | `309` | `1377` | — | **`459/103`（`~4.45x`）** | **`> 3/1`（含 `common.py` 仍 `779/245 ~ 3.17x > 3/1`）** |
| **`M_AUDIT` / `R_AUDIT`** | `PENDING` | `PENDING` | — | **`PENDING_REAL_HUMAN_TIMING`** | 代数上界 `-34136/19055 (~-1.79x)` |
| **`STOP-2` 判决** | — | — | — | `S2-A: CLEARED`, **`S2-B: TRIGGERED`** | **`two_metrics_over_3x_engine = True`** |

---

## 四、文件指纹（SHA-256）与实测验证记录

### 1. 实测验证命令与输出摘要
1. `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b2/run_exp_b2.py` → **退出码 `0`**：
   - AST 卫生 6 文件全 `asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]`；
   - 冻结 `exp_b/{cost_counter.py, d_ledger.py}` SHA-256 `match=True`；
   - 用例矩阵 **`26/26`** 匹配，`Well-typed #[] elaboration policy ok: True`（`8` 项双臂捕获、`13` 项 `D-Phi` 独有捕获、`5` 项正例），`S2-A: CLEARED`、`S2-B: TRIGGERED`。
2. `python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_b2 -p "test_*.py" -v` → **退出码 `0`**：
   - `Ran 10 tests in 118.059s — OK`（含 [`test_common_and_ledger.py`](test_common_and_ledger.py) `4` 项与 [`test_exp_b2.py`](test_exp_b2.py) `6` 项）。

### 2. `shasum -a 256` 核验清单
| 文件 | SHA-256 | 状态 |
|---|---|---|
| [`exp_b/cost_counter.py`](../exp_b/cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **冻结未改** |
| [`exp_b/d_ledger.py`](../exp_b/d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **冻结未改** |
| [`formal/Dao/Test/PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) | `5f4d9675ee4a6ef22aa13210c872ab5ba732cd481c4807ec51fb67194427ba8e` | Option A+ 内核导出 |
| [`common.py`](common.py) | `26e36d052bd2d7e0118d4d29a896e4ef27980be3fa90f9a66f77ea761a62ac11` | 新建 |
| [`d_ledger.py`](d_ledger.py) | `022313eb6361fa7b6fb181bc7fd74fe84ec299ec2be73817c95e816913f0ab02` | 新建 |
| [`d_phi.py`](d_phi.py) | `e3ef2fc491e022b3280c63a054ff32cd1fd14f2170451ddc8127055efa8ff126` | 新建 |
| [`targets.py`](targets.py) | `d7cfce2cc44a893c00b123f7f0992fc2467bf203bb8ad715bf9960c60bee65b4` | 新建 |
| [`cost_counter.py`](cost_counter.py) | `aa6b6b26c7062aeaf1151ad33a3480ed938d2e6c197bac8a9ea852bc98264798` | 新建 |
| [`run_exp_b2.py`](run_exp_b2.py) | `ee5d16d35cb3ba3d77b9e52fee768cdcc3a0c69263f2ea0c303695262c8e03e5` | 新建 |
| [`test_common_and_ledger.py`](test_common_and_ledger.py) | `6a436dad176e6bf77574dd19805a5e89d2755c94b44aa5ad230e3f39eda6ed07` | 新建 |
| [`test_exp_b2.py`](test_exp_b2.py) | `4c51f4703d39ba4baac73cde98664000e7afb1e7a791bbfc2ec8e9612d50caae` | 新建 |
