# `v0.1b` 实验 B2（双轨收敛：强化 `D-Ledger` + 极薄加法 `ΔΦ` 层）实测报告

> **日期：** 2026-12-17  
> **上游依据：** [`34-option-a-plus-astra-audit.zh.md`](../34-option-a-plus-astra-audit.zh.md)（`P0-01`..`P0-04`、`P1-04`..`P1-07`）、[`33-stage2-p0-reaudit-astra.zh.md`](../33-stage2-p0-reaudit-astra.zh.md)、[`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md)、[`26-blueprint-v5-final.zh.md`](../26-blueprint-v5-final.zh.md)  
> **内核导出器：** [`formal/Dao/Test/PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean)（`624 M_LOC`、`293 rule_units`；支持 `And.intro` 分支 `proofIndices` + `proofBranchesResolved`、`.proj`/zeta 消减、`reducible`/`abbrev` 展开、`let rec` 递归判定、`conclusionPretty` 与 `structureFieldTypes`）  
> **总体结论（诚实汇报）：**
> 1. **极薄加法 `D-Phi = evaluate_d_ledger + ΔΦ` 闭环成立（`36/36` 用例 + `14/14` `unittest` 全通过）：** [`d_phi.py`](d_phi.py) 保持在 **`455 M_LOC`**（较前版 `745 M_LOC` 削减 `39%`），首位强制调用 [`evaluate_d_ledger`](d_ledger.py#L206) 并无条件继承其全部拒收与 `Inconsistent`/`Refuted`/`BLOCK` 裁决，数学上保证 `D-Phi ⊇ D-Ledger`（闭合 `P1-06` 空 `slot_ref` 漏放与未入表 `binder_index=999` 绕过反例）。
> 2. **双臂强化后的真实分化与诚实说明（`S2-A: CLEARED`）：**
>    - 在双臂接收完全一致的共享输入（`actual_state`、`handoff_table`、`receipts`、`export_bundles`、`eval_data_isolated`）下，强化后的 [`d_ledger.py`](d_ledger.py) 已对称拦截 **`11` 项**负例（含 `slot_ref=""` 驳斥、`binder_index=999` 越界及未入表额外回执 `receipt_unregistered_lean_decl`、缺失 `handoff_evidence_digest`、`HandoffTable` 空像/损存/绝境、伪造 `evidence_digest`、错误比例、激活制动、自定义公理与良型失败）；
>    - `D-Phi \ D-Ledger` 仍保留两类不可退化的真实捕获：**`4` 项共享输入 `D-TB2` 域规则捕获**（回执对越界状态诚实签发 `actual_state_digest`，`D-Ledger` 放行而 `D-Phi` 按 `multiSeasonSustainabilityIff` 五项前提拦截）与 **`10` 项良型 `#[]` `--file` `ΔΦ` 内核证明锥捕获**（显式隔离 `KernelObligsSpec` 的分支 `proofIndices`、`.proj` 消减、死局部/beta 归约、`abbrev` 展开、`let rec`、`[Inhabited]` 与结构体字段类型检查，因 `D-Ledger` 依 [`27` §4.2](../27-v01b-stop2-cost-spec.zh.md#L89-L93) 不做证明锥检验）；另有 **`5` 项** `UseDecl`/`WallTaint`/锚点调换契约单测。
> 3. **对齐 [`27` §3](../27-v01b-stop2-cost-spec.zh.md#L43-L81) 双口径测算下，`STOP-2 S2-B` 暂未触发（`NOT_TRIGGERED_YET (PENDING_R_AUDIT)`）：**
>    - **View A（[`27` §3](../27-v01b-stop2-cost-spec.zh.md#L43-L81) 加法口径——共享 [`common.py`](common.py) + [`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) 计入双臂基座，引擎+靶标同口径合并）：** `R_LOC = 2483/1786 (~1.39x)`，`R_SPEC = 2713/1304 (~2.08x)`，`R_AUDIT` 代数上界 `3/1 (~3.00x)`；
>    - **View B（严格最坏口径——`100%` [`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) 仅计入 `D-Phi` 分子）：** `R_LOC = 2483/1162 (~2.13x)`，`R_SPEC = 2713/1011 (~2.68x)`，`R_AUDIT` 代数上界 `3/1 (~3.00x)`；
>    - 两项主视角均满足 `R_LOC <= 3` 且 `R_SPEC <= 3`（纯 `ΔΦ` 边际 `d_phi/d_ledger` 为 `R_LOC = 455/372 (~1.22x)`、`R_SPEC = 246/163 (~1.50x)`；仅引擎最坏 `(d_ledger+d_phi+PhiExport)/d_ledger` 为 `1451/372 (~3.90x)` / `702/163 (~4.30x)`）；
>    - **人工工时诚实声明：** `M_AUDIT` 与 `R_AUDIT` 保持 **`PENDING_REAL_HUMAN_TIMING`**，未编造任何人工小时数，最终 `STOP-2 S2-B` 需待实测独立人工审计工时 `M_AUDIT` 后终判。

---

## 一、对 [`34-option-a-plus-astra-audit.zh.md`](../34-option-a-plus-astra-audit.zh.md) `P0`/`P1` 闭环矩阵

| 原审查缺陷 | 双轨收敛修复实现 | 实测验证用例 |
|---|---|---|
| **`P0-01` + `P1-04`**（`branchUsedBinders` 只查结论、`.proj` 未消减、死局部、`abbrev` 未展开、`.below` 误判与 `let rec` 漏判） | [`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) 输出 `proofIndices`/`proofBranchesResolved`、`reduceExprDeep` 消减 `.proj`/zeta、`Meta.whnf` 展开 `reducible`/`abbrev`、同模块辅助Walk捕获 `let rec` 并移除 `.below` 后缀误判；[`d_phi.py`](d_phi.py) 强制校验 `proofBranchesResolved == True`、`proofIndices` 与 `structureFieldTypes` | `FILE-neg-left-vs-right-branch`、`FILE-neg-proj-and-left`、`FILE-neg-dead-let-concl`、`FILE-neg-abbrev-higher-order`、`FILE-neg-let-rec-go`、`FILE-pos-foo-non-rec-below`、`test_astra34_phi_export_kernel_counterexamples` |
| **`P0-02`**（7 元 `SemanticKey` 缺失、正例 `tb1_mig` 错绑 `16` 与 `actual_in_d` 错绑 `0`、`binder_index=999` 放行、`_mk_binding` 造占位符、`type_digest` 缺结论体与字段类型） | [`common.py`](common.py) 引入 7 元 `SemanticKey`、升级 `BindingId`（忽略易变 `fvar_id`）及含 `conclusionPretty`/`structureFieldTypes` 的 `compute_type_digest`；[`targets.py`](targets.py) 删除占位符回退，修正 `tb1_mig`=`15` (`mig`)、`tb1_actual_in_d`=`15` (`hDx₀`)、`tb2_actual_in_d`=`1` (`hInitCap`)、`tb3_actual_in_d`=`13` (`hCover`)；双臂同拒 `binder_index=999` | `TB1-neg-binder-999-parity`、`test_real_binder_indices_fixed_p0_02_and_p1_05`、`test_astra34_domain_empty_obligs_slot_ref_empty_and_oob_binder` |
| **`P0-03`**（`verify_theorem_anchor` 允许调换同形无关定理、空 `obligs_specs` 放行、`eval_domain_rules` `1 in (True,)` 误过） | [`d_phi.py`](d_phi.py) `verify_theorem_anchor` 强制 `declKind == "theorem"`、`axioms == []` 与完整 `expected_type_digest`；拒绝空 `obligs_specs`（`empty_obligs_specs`）；`eval_domain_rules` 的 `"in"` 改用 `strict_member` | `TB1-neg-unrelated-anchor-swap`、`test_astra34_phi_export_kernel_counterexamples`、`test_astra34_domain_empty_obligs_slot_ref_empty_and_oob_binder` |
| **`P0-04` + `P1-05` + `P1-06`**（非对称输入、`T-B2` 缺 3 项前提、`T-B3` `handoff_table` 可选与无摘要交叉验证、`slot_ref=""` 驳斥在 `D-Phi` 丢失） | 双臂接收完全同源 `receipts` / `actual_state` / `handoff_table` / `export_bundles`；`T-B2` `D-TB2` 补齐 `multiSeasonSustainabilityIff` 全 5 项前提（`0 < broodMin`、`0 < floor`、`0 < harvest`、`floor <= init_stock`、`init_stock <= regen_cap`）；`T-B3` 强制 `requires_handoff=True` + `handoff_evidence_digest`；`evaluate_d_phi` 首位调用 `evaluate_d_ledger` 继承所有 `Inconsistent`/`Refuted`/`BLOCK` | `TB2-neg-floor-zero-actualInD`、`TB2-neg-harvest-zero-actualInD`、`TB2-neg-init-below-floor-actualInD`、`TB3-neg-missing-handoff-digest-parity`、`TB1-neg-slot-ref-empty-refute-parity` |
| **`P1-07` + 勘误修复**（`cost_counter.py` 口径对齐与旧版 `#L23` 误将 `P1-09` 归入 `HandoffTable`） | [`cost_counter.py`](cost_counter.py) 引擎+靶标同口径合并计算 View A（共享基座）与 View B（最坏单担 `PhiExport.lean`）；勘误说明：`P1-09` 实为 Exp C 纪元迁移资格问题（见 [`exp_c/verify_v5_fsm.py`](../exp_c/verify_v5_fsm.py)），非 `HandoffTable`（`P1-05`） | 见下表（§三） |

---

## 二、真实模块与合意 `--file` 对照矩阵（`36/36`）

- **正例通过（`6` 项）：**
  - 真实 Lean 模块正例（`3` 项）：`TB1-pos-real`、`TB2-pos-real`、`TB3-pos-real`。
  - 合意 `#[]` `--file` 变异正例（`3` 项）：`FILE-pos-alpha-rename-numeric`、`FILE-pos-rename-i`、`FILE-pos-foo-non-rec-below`（验证 `foo.below` 不再误判递归）。
- **双臂对称拦截负例（`11` 项，`D-Ledger` 与 `D-Phi` 同判拒绝）：**
  `TB3-neg-stock-5-to-4-parity`、`TB3-neg-deadend-o2-parity`、`TB3-neg-empty-image-parity`（同判 `Inconsistent`）、`TB3-neg-missing-handoff-digest-parity`、`TB1-neg-spoof-evidence-digest`、`TB2-neg-wrong-ratio-parity`、`TB3-neg-active-brake-parity`、`TB1-neg-slot-ref-empty-refute-parity`（同判 `Refuted`）、`TB1-neg-binder-999-parity`、`FILE-neg-custom-axiom-parity`、`FILE-neg-ill-typed-parity`。
- **`D-Phi \ D-Ledger` 分化捕获（`19` 项，按来源诚实分列）：**
  - **共享输入域规则（`4` 项）：** `TB2-neg-floor-zero-actualInD`、`TB2-neg-harvest-zero-actualInD`、`TB2-neg-init-below-floor-actualInD`、`TB2-neg-open-bay-actualInD`（回执诚实签发坏态摘要，`D-Ledger` 核验摘要与类型通过，而 `D-Phi` 的 `actualInD` 域谓词规则拦截）。
  - **内核 `ΔΦ` 证明锥 `--file`（`10` 项，隔离 `KernelObligsSpec`）：** `FILE-neg-left-vs-right-branch`、`FILE-neg-proj-and-left`、`FILE-neg-dead-let-concl`、`FILE-neg-cross-decl-unused`、`FILE-neg-typed-let-shadow`、`FILE-neg-branch-missing-binder`、`FILE-neg-abbrev-higher-order`、`FILE-neg-inst-implicit`、`FILE-neg-let-rec-go`、`FILE-neg-struct-missing-field`。
  - **`UseDecl` / 污名 / 锚点契约（`5` 项）：** `TB1-neg-premise-alias-actualInD`、`TB1-neg-eff-without-anchor`、`TB1-neg-unrelated-anchor-swap`、`TB1-neg-taint-str-false-m4`、`TB1-neg-taint-unknown-bit16`。

---

## 三、`STOP-2` 对称工程代价实测（View A 与 View B 并列）

### 1. 分文件物理有效行与规则单元
| 组件 | `M_LOC` | `rule_units` / `M_SPEC` | 归属说明 |
|---|---:|---:|---|
| [`common.py`](common.py) | `593` | `241` | 双臂共享基础设施 |
| [`PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) | `624` | `293` | View A 共享基座 / View B 单计 `D-Phi` |
| [`d_ledger.py`](d_ledger.py) | `372` | `163` | `D-Ledger` 核心引擎（双臂共用） |
| [`d_phi.py`](d_phi.py) | `455` | `246` | 极薄 `ΔΦ` 增量层（较 `745` 降 `39%`） |
| `T-B1..3` 靶标构建器（[`targets.py`](targets.py) 全文 `989`） | `197` → `439`（`+242`） | `607` → `1770`（`+1163`） | `T-B1: 69→148`, `T-B2: 67→157`, `T-B3: 61→134` |

### 2. 双口径 `R_LOC` / `R_SPEC` 与 `STOP-2` 判决
| 口径视图 | `D-Ledger` (`LOC` / `SPEC`) | `D-Phi` (`LOC` / `SPEC`) | `R_LOC` | `R_SPEC` | `R_AUDIT` 上界 & 判决 |
|---|---:|---:|---|---|---|
| **View A（`27` §3 共享基座加法）** | `1786` / `1304` | `2483` / `2713` | **`2483/1786 (~1.39x)`** | **`2713/1304 (~2.08x)`** | `3/1 (~3.00x)`，`two>3x=False` |
| **View B（最坏 `PhiExport` 单计 `D-Phi`）** | `1162` / `1011` | `2483` / `2713` | **`2483/1162 (~2.13x)`** | **`2713/1011 (~2.68x)`** | `3/1 (~3.00x)`，`two>3x=False` |
| **仅引擎最坏** `(d_ledger+d_phi+PhiExport)/d_ledger` | `372` / `163` | `1451` / `702` | `1451/372 (~3.90x)` | `702/163 (~4.30x)` | 仅引擎对比 |
| **纯 `ΔΦ` 边际** `d_phi / d_ledger` | `372` / `163` | `455` / `246` | `455/372 (~1.22x)` | `246/163 (~1.50x)` | 仅 `ΔΦ` 增量对比 |
| **`M_AUDIT` / `R_AUDIT`** | `PENDING` | `PENDING` | — | **`PENDING_REAL_HUMAN_TIMING`** | **`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`** |

---

## 四、实测命令与 SHA-256 指纹

1. `python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b2/run_exp_b2.py` → **退出码 `0`**：
   - AST 卫生 6 文件全 `asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]`；
   - 冻结 `exp_b/{cost_counter.py, d_ledger.py}` SHA-256 `match=True`；
   - 用例矩阵 **`36/36`** 匹配（`6` 正、`11` 双臂拦截、`19` `D-Phi` 独有捕获），`S2-A: CLEARED`、`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`。
2. `python3 -B -m unittest discover -s /Users/ren/theories/docs/design/nature-of-wen/exp_b2 -p "test_*.py" -v` → **退出码 `0`**：
   - `Ran 14 tests in 131.135s — OK`（[`test_common_and_ledger.py`](test_common_and_ledger.py) `8` 项 + [`test_exp_b2.py`](test_exp_b2.py) `6` 项）。

| 文件 | SHA-256 | 状态 |
|---|---|---|
| [`exp_b/cost_counter.py`](../exp_b/cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **冻结未改** |
| [`exp_b/d_ledger.py`](../exp_b/d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **冻结未改** |
| [`formal/Dao/Test/PhiExport.lean`](../../../../formal/Dao/Test/PhiExport.lean) | `2fd57091846441044a4d19958d6c877b0650963aefa67d1de82436df57538dc0` | 硬化内核导出 |
| [`common.py`](common.py) | `702c15cea825589a65c7db4207ab4e166a5e9e31363f92c955242dbccd83fec1` | Option B 基座 |
| [`d_ledger.py`](d_ledger.py) | `9c1557a25a5969914ed99091f57410f1e9c17faacf589213992d39778c3cfee9` | 硬化 `D-Ledger` |
| [`d_phi.py`](d_phi.py) | `ee8ee228e8406f46a51ece5b3fe483a44add5a8af215719e24344f7c16bd6440` | 极薄 `ΔΦ` 层 |
| [`targets.py`](targets.py) | `3094b4594321c280c2788d56feaaf4f07f355ec5aa67cb32962a2c2564324fc8` | 修正靶标与用例 |
| [`cost_counter.py`](cost_counter.py) | `834d509e31118b32d35831d20ea105a6d135a835bc7bc29944f90425e2a98e59` | 双口径计数器 |
| [`run_exp_b2.py`](run_exp_b2.py) | `c6b2d87dd594d6227535a79c4215e68e740656005c9a9ea29d607e1177711574` | 运行器 |
| [`test_common_and_ledger.py`](test_common_and_ledger.py) | `a86d3336061b3e3ca07df0f252e2c9b20b2337a6f46b024c34e04b15db715d89` | `common`/`ledger` 单测 |
| [`test_exp_b2.py`](test_exp_b2.py) | `581061914bffff07d27c8d015db0df52f79a1f37fdd22c6c8c58d352189da901` | 终审回归单测 |
