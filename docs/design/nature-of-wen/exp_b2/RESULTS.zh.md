# `v0.1b` 实验 B2（Phase 1 吸收压力测试：Group B/C 收入 `M1`/`M3`/`M4` 与纯 `ΔΦ_min` 剥离）实测报告

> **日期：** 2026-12-18（基于 2026-12-17 双轨收敛基线做 Phase 1 诚实吸收压力测试）  
> **上游依据：** [`34-option-a-plus-astra-audit.zh.md`](../34-option-a-plus-astra-audit.zh.md)、[`35-option-b-convergence.zh.md`](../35-option-b-convergence.zh.md)、[`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md)  
> **内核导出器：** [`formal/Dao/Test/PhiExport.lean`](../../../../formal/Dao/Tools/PhiExport.lean)（`624 M_LOC`、`293 rule_units`，未改动）  
> **总体结论（诚实汇报，零换壳）：**
> 1. **诚实吸收边界成立（`36/36` 用例 + `16/16` `unittest` 全通过，无 `eval_domain_rules` 偷渡）：**
>    - **Group B（`10` 项 `PhiExport.lean` 内核证明锥检查）** 全部吸收进 `M1`（[`d_ledger.py`](d_ledger.py) 的 `LeanKernelTarget` + `_check_kernel_proof_cone` / `verify_lean_export_target`）；
>    - **Group C.1–C.3（`3` 项契约与污名检查）** 全部吸收进 `M3/M4`（[`d_ledger.py`](d_ledger.py) 的 `requires_actual_state` 唯一 `"actual_in_d"` 角色约束、`WallTaint` 位掩码 `KNOWN_TAINT_MASK = 15` 校验、以及 `m4_risk_authorized` 严格布尔门禁）；
>    - [`d_phi.py`](d_phi.py) 剥离为**纯 `ΔΦ_min`**（`298 M_LOC`、`119 rule_units`，较吸收前 `455 M_LOC` / `246 rule_units` 分别再降 **`34.5%`** 与 **`51.6%`**）：仅保留 `AdmittedDomain` + `eval_domain_rules`（`Gate A/B/D` `actualInD` + `init_cover_anchor` / `invariant_w_anchor`）、`TAINT_EFF` 的 `verify_theorem_anchor` 消解、以及 `dep_edges` 反循环 `Gate C`；[`d_ledger.py`](d_ledger.py) 中**零** `eval_domain_rules` 复制或 DSL 偷渡（由 [`test_no_shell_game_layer_boundary`](test_exp_b2.py#L48-L52) 单测强守）。
> 2. **吸收后 `36/36` 真实分化矩阵（`6` 正 / `24` `Base-4` 对称拦截 / `6` 残余 `ΔΦ_min` 捕获，`S2-A: CLEARED`）：**
>    - **正例通过（`6` 项）：** `TB1-pos-real`、`TB2-pos-real`、`TB3-pos-real` 与 `3` 项良型 `#[]` `--file` 变异正例。
>    - **`Base-4` 对称拦截（`24` 项）：** `11` 项原基线负例 + **`10` 项 Group B**（`M1` `LeanKernelTarget` 证明锥） + **`3` 项 Group C.1–C.3**（`TB1-neg-premise-alias-actualInD`、`TB1-neg-taint-str-false-m4`、`TB1-neg-taint-unknown-bit16`）。
>    - **残余 `ΔΦ_min` 捕获（`6` 项，`D-Ledger` 放行而 `D-Phi` 拦截）：** **`4` 项共享输入 `D-TB2` `actualInD` 域规则捕获**（`TB2-neg-floor-zero-actualInD`、`TB2-neg-harvest-zero-actualInD`、`TB2-neg-init-below-floor-actualInD`、`TB2-neg-open-bay-actualInD`） + **`2` 项锚点与终止消解捕获**（`TB1-neg-unrelated-anchor-swap`、`TB1-neg-eff-without-anchor`）。
> 3. **吸收前后 `M_LOC` / `M_SPEC` 与 `STOP-2` 双口径对比（`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`）：**
>    - **View A（[`27` §3](../27-v01b-stop2-cost-spec.zh.md#L43-L81) 加法口径）：** `R_LOC` 由 `2483/1786 (~1.39x)` 降至 **`2499/2073 (~1.20x)`**，`R_SPEC` 由 `2713/1304 (~2.08x)` 降至 **`2209/1793 (~1.23x)`**；
>    - **View B（最坏 `PhiExport.lean` 单计 `D-Phi`）：** `R_LOC` 由 `2483/1162 (~2.13x)` 降至 **`2499/1449 (~1.72x)`**，`R_SPEC` 由 `2713/1011 (~2.68x)` 降至 **`2209/1500 (~1.47x)`**；
>    - **仅引擎最坏** `(d_ledger+d_phi+PhiExport)/d_ledger` 由 `1451/372 (~3.90x)` / `702/163 (~4.30x)` 首次整体压至 **`1460/538 (~2.71x)` / `649/237 (~2.73x)`**（两项均 `< 3.00x`）；**纯 `ΔΦ_min` 边际** `d_phi/d_ledger` 降至 **`298/538 (~0.55x)`**（`M_LOC`）与 **`119/237 (~0.50x)`**（`M_SPEC`）；
>    - **人工工时诚实声明：** `M_AUDIT` 与 `R_AUDIT` 保持 **`PENDING_REAL_HUMAN_TIMING`**，未编造任何人工小时数。

---

## 一、吸收前 vs 吸收后量化对照表

### 1. 分文件物理有效行（`M_LOC`）与规则单元（`M_SPEC` / `rule_units`）
| 组件 | 吸收前 `M_LOC` / `SPEC` | 吸收后 `M_LOC` / `SPEC` | 变化与归属说明 |
|---|---:|---:|---|
| [`common.py`](common.py) | `593` / `241` | `593` / `241` | 未改动，双臂共享基础设施 |
| [`PhiExport.lean`](../../../../formal/Dao/Tools/PhiExport.lean) | `624` / `293` | `624` / `293` | 未改动，View A 共享基座 / View B 单计 `D-Phi` |
| [`d_ledger.py`](d_ledger.py) | `372` / `163` | **`538` / `237`** | `+166 M_LOC` / `+74 units`：吸收 Group B 证明锥 + Group C.1–C.3 |
| [`d_phi.py`](d_phi.py) | `455` / `246` | **`298` / `119`** | `-157 M_LOC (-34.5%)` / `-127 units (-51.6%)`：纯 `ΔΦ_min` |
| `T-B1..3` `D-Ledger` 构建器 | `197` / `607` | **`318` / `1022`** | `T-B1: 110/360`, `T-B2: 116/351`, `T-B3: 92/311` |
| `T-B1..3` `ΔΦ_min` 增量（[`targets.py`](targets.py) 全文 `1396`） | `+242` / `+1163` | **`+128` / `+297`** | `T-B1: +35/+86`, `T-B2: +53/+123`, `T-B3: +40/+88`（增量降 `47.1%`/`74.5%`） |

### 2. 双口径 `R_LOC` / `R_SPEC` 与 `STOP-2` 判决对比
| 口径视图 | 吸收前（`R_LOC` / `R_SPEC`） | 吸收后 `D-Ledger` (`LOC`/`SPEC`) | 吸收后 `D-Phi` (`LOC`/`SPEC`) | 吸收后 `R_LOC` | 吸收后 `R_SPEC` |
|---|---|---:|---:|---|---|
| **View A（`27` §3 共享基座加法）** | `2483/1786 (~1.39x)` / `2713/1304 (~2.08x)` | `2073` / `1793` | `2499` / `2209` | **`833/691 (~1.20x)`** | **`2209/1793 (~1.23x)`** |
| **View B（最坏 `PhiExport` 单计 `D-Phi`）** | `2483/1162 (~2.13x)` / `2713/1011 (~2.68x)` | `1449` / `1500` | `2499` / `2209` | **`119/69 (~1.72x)`** | **`2209/1500 (~1.47x)`** |
| **仅引擎最坏** `(d_ledger+d_phi+PhiExport)/d_ledger` | `1451/372 (~3.90x)` / `702/163 (~4.30x)` | `538` / `237` | `1460` / `649` | **`730/269 (~2.71x)`** | **`649/237 (~2.73x)`** |
| **纯 `ΔΦ_min` 边际** `d_phi / d_ledger` | `455/372 (~1.22x)` / `246/163 (~1.50x)` | `538` / `237` | `298` / `119` | **`149/269 (~0.55x)`** | **`119/237 (~0.50x)`** |
| **`M_AUDIT` / `R_AUDIT`** | `PENDING_REAL_HUMAN_TIMING` | `PENDING` | `PENDING` | — | **`S2-B: NOT_TRIGGERED_YET`** |

---

## 二、吸收后 `36/36` 用例矩阵分群明细

- **正例通过（`6` 项，`D-Ledger = PASS` 且 `D-Phi = Valid`）：**
  - 真实 Lean 模块（`3` 项）：`TB1-pos-real`、`TB2-pos-real`、`TB3-pos-real`。
  - 合意 `#[]` `--file` 变异正例（`3` 项）：`FILE-pos-alpha-rename-numeric`、`FILE-pos-rename-i`、`FILE-pos-foo-non-rec-below`。
- **`Base-4` 对称拦截（`24` 项，`D-Ledger` 与 `D-Phi` 同步拒绝）：**
  - **原基线对称负例（`11` 项）：** `TB3-neg-stock-5-to-4-parity`、`TB3-neg-deadend-o2-parity`、`TB3-neg-empty-image-parity`、`TB3-neg-missing-handoff-digest-parity`、`TB1-neg-spoof-evidence-digest`、`TB2-neg-wrong-ratio-parity`、`TB3-neg-active-brake-parity`、`TB1-neg-slot-ref-empty-refute-parity`、`TB1-neg-binder-999-parity`、`FILE-neg-custom-axiom-parity`、`FILE-neg-ill-typed-parity`。
  - **Group B 吸收进 `M1` `LeanKernelTarget`（`10` 项）：** `FILE-neg-left-vs-right-branch`、`FILE-neg-proj-and-left`、`FILE-neg-dead-let-concl`、`FILE-neg-cross-decl-unused`、`FILE-neg-typed-let-shadow`、`FILE-neg-branch-missing-binder`、`FILE-neg-abbrev-higher-order`、`FILE-neg-inst-implicit`、`FILE-neg-let-rec-go`、`FILE-neg-struct-missing-field`。
  - **Group C.1–C.3 吸收进 `M3/M4`（`3` 项）：** `TB1-neg-premise-alias-actualInD`（`requires_actual_state=True` 唯一 `"actual_in_d"` 角色约束）、`TB1-neg-taint-str-false-m4`（`m4_risk_authorized` 严格布尔门禁）、`TB1-neg-taint-unknown-bit16`（`KNOWN_TAINT_MASK = 15` 位掩码校验）。
- **残余 `ΔΦ_min` 独有捕获（`6` 项，`D-Ledger = PASS` 而 `D-Phi = Incomplete`）：**
  - **共享输入 `D-TB2` `actualInD` 域规则（`4` 项）：** `TB2-neg-floor-zero-actualInD`、`TB2-neg-harvest-zero-actualInD`、`TB2-neg-init-below-floor-actualInD`、`TB2-neg-open-bay-actualInD`。
  - **`ΔΦ_min` 锚点调换与 `TAINT_EFF` 终止消解（`2` 项）：** `TB1-neg-eff-without-anchor`、`TB1-neg-unrelated-anchor-swap`。

---

## 三、实测命令与刷新 SHA-256 指纹

1. `python3 -B -O docs/design/nature-of-wen/exp_b2/run_exp_b2.py`（于工作树 `/Users/ren/.gemini/antigravity/worktrees/theories/phi-expb2` 执行）→ **退出码 `0`**：
   - AST 卫生 6 文件全 `asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]`；
   - 冻结 `exp_b/{cost_counter.py, d_ledger.py}` SHA-256 `match=True`；
   - 用例矩阵 **`36/36`** 匹配（`6` 正、`24` `Base-4` 对称拦截、`6` 残余 `ΔΦ_min` 捕获），`S2-A: CLEARED`、`S2-B: NOT_TRIGGERED_YET (PENDING_R_AUDIT)`。
2. `python3 -B -m unittest discover -s docs/design/nature-of-wen/exp_b2 -p "test_*.py" -v` → **退出码 `0`**：
   - `Ran 16 tests in 137.444s — OK`（[`test_common_and_ledger.py`](test_common_and_ledger.py) `9` 项 + [`test_exp_b2.py`](test_exp_b2.py) `7` 项）。

| 文件 | SHA-256 | 状态 |
|---|---|---|
| [`exp_b/cost_counter.py`](../exp_b/cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **冻结未改** |
| [`exp_b/d_ledger.py`](../exp_b/d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **冻结未改** |
| [`formal/Dao/Test/PhiExport.lean`](../../../../formal/Dao/Tools/PhiExport.lean) | `2fd57091846441044a4d19958d6c877b0650963aefa67d1de82436df57538dc0` | 内核导出未改 |
| [`common.py`](common.py) | `702c15cea825589a65c7db4207ab4e166a5e9e31363f92c955242dbccd83fec1` | 共享基座未改 |
| [`d_ledger.py`](d_ledger.py) | `d9454ff8dc6cf5e6dc38147da5248fdec1bd57ec660f5165e3569456218f52e3` | 吸收 Group B + C.1–C.3 |
| [`d_phi.py`](d_phi.py) | `ffcf3643b0c9074365ad572be7b6dbee21868954c0bb07d543d27b76182809fd` | 纯 `ΔΦ_min` |
| [`targets.py`](targets.py) | `8770789552b62dabe242ae3057efd253f6c8466bf6bd288bff151317243c5d4c` | 更新靶标与 `6/24/6` 矩阵 |
| [`cost_counter.py`](cost_counter.py) | `834d509e31118b32d35831d20ea105a6d135a835bc7bc29944f90425e2a98e59` | 双口径计数器 |
| [`run_exp_b2.py`](run_exp_b2.py) | `5fe192f90220fe8461cc724809a7da8a2304e521cc148b4833560588220390a2` | 吸收后分群报告 |
| [`test_common_and_ledger.py`](test_common_and_ledger.py) | `8932b29a7bdabce4f6cc2a3e83ec945d8137213a6ad5d9bb92c89fe5043db6b6` | `common`/`M1`–`M4` 单测 |
| [`test_exp_b2.py`](test_exp_b2.py) | `3c1f5d913e938579fd25ba73a287616b374f2cfbb5cb07abd47170ecdc415a01` | 吸收后回归单测 |
