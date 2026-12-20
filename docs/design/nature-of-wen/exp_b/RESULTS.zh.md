# `v0.1b` 实验 B 原型与 `STOP-2` 工程代价实测报告（v1 → v2 → v3 → v4 P0-Hardened）

> **日期：** 2026-12-17  
> **上游规范：** [`27-v01b-stop2-cost-spec.zh.md`](../27-v01b-stop2-cost-spec.zh.md)（冻结口径）、[`26-blueprint-v5-final.zh.md`](../26-blueprint-v5-final.zh.md) §2.2、§4.2、[`32-stage2-astra-review.zh.md`](../32-stage2-astra-review.zh.md)（`P0-01`..`P0-04`、`P1-04`..`P1-07`）  
> **结论摘要（诚实报告）：**
> 1. **v1 历史记录（`STOP-2 TRIGGERED`）：** 初版原型测得 `R_LOC = 115/38 (~3.02x)`、`R_SPEC = 277/39 (~7.10x)`，触发 `STOP-2` 砍薄预警。
> 2. **v2 / v3 历史记录（因存在 `P0-01`..`P0-04` 绕过缺口而被 Astra 驳回）：** v3 在冻结 `cost_counter.py` / `d_ledger.py` 下表面测得 `R_LOC = 71/24 (~2.95x)`、`R_SPEC = 3/1 (~3.00x)`；但独立红队审查（[`32-stage2-astra-review.zh.md`](../32-stage2-astra-review.zh.md)）指出其存在跨声明词符并集、`slot_ref == ""` 主回执广播、`AdmittedDomain(*dom_spec, True, True)` 与 `eff_termination_proved=None` 默认放行、以及事后修改 Python 对象替代真实 Lean 源码变异等 4 项 `P0` 阻塞，v3 声明的 `S2-A: CLEARED` 被撤回。
> 3. **v4 P0-Hardened 真实重测（`S2-A: CLEARED` 实证成立，但 `S2-B: TRIGGERED` 诚实触发）：** 在**裁判 `cost_counter.py` 与基线 `d_ledger.py` 仍逐字节冻结（SHA-256 精确一致）**、0 压缩行（全部 `<= 100` 字符）、0 分号、0 裸 `assert`、0 浮点的前提下，完整封堵 `P0-01`..`P0-04` 与 `P1-04`..`P1-06` 后：
>    - **端到端独有捕获成立（`S2-A: CLEARED`）：** 除 `13/13` 基线用例（`7` 项独有捕获）与 `9/9` 单元测试变异（`6` 项独有捕获）外，新增的**临时目录 `.lean` 源码实时变异 + 有限 `Handoff.after` 转移表 + 对等原包端到端套件**（`13` 组 E2E 全部通过）独立产出 **`8` 项 `D-Phi \ D-Ledger` 真实独有捕获**，且 4 组 Astra P0 反例回归全通过。
>    - **诚实代价测算触发 `3×` 红线（`S2-B: TRIGGERED`）：** 真实接入字符串字面量剥离、`namespace`/缩进边界解析、特定结论分支体提取、局域遮蔽、`HigherOrderCallback`/`TypeclassBlackbox` 实判定、`FiniteStruct` 全字段声明、Lean 域证明锚点在线核验与 `WallTaint` 阻断后，`d_phi.py` 增至 **`983` `M_LOC`**（总 `M_LOC` `360 → 1419`，**`R_LOC = 473/120 (~3.94x)`**），`M_SPEC` 增至 **`480`（vs `143`，`R_SPEC = 480/143 (~3.35x)`）**，`two_metrics_over_3x = True`，依法**触发 `STOP-2 Rule S2-B`**（不允许未经砍薄直接按完整 v4 形态放行至实验 D，必须按 `27` §3.3 进一步砍薄引擎/声明层或只保留 `D-Ledger`）。
> 4. **人工工时诚实声明：** `M_AUDIT` 与 `R_AUDIT` 保持 **`PENDING_REAL_HUMAN_TIMING`**，未编造任何人工小时数。

---

## 一、`v1 → v2 → v3 → v4 (P0-Hardened)` 演化对比总表

| 度量项 | `v1` | `v2` | `v3`（含 P0 缺口，已撤回） | `v4 (P0-Hardened)`（本版） | `v3 → v4` 真实变化说明 |
|---|---|---|---|---|---|
| **裁判 `cost_counter.py` / 基线 `d_ledger.py`** | 冻结基线 | 逐字节未变 | 逐字节未变 | **逐字节未变**（SHA-256 一致） | 严守 `27` §3.1/§4 不改裁判 |
| **引擎 `M_LOC`（`D-Ledger` / `D-Phi_inc` / `D-Phi_total`）** | `266` / `423` / `689` | `266` / `403` / `669` | `266` / `647` / `913` | `266` / **`983`** / **`1249`** | 补齐真实词法/作用域/分支/高阶/遮蔽/锚点/污名阻断 |
| **三靶标适配 `M_LOC`（`D-Ledger` → `D-Phi`）** | `76` → `422` | `94` → `152` | `94` → `152` | `94` (`22+38+34`) → **`170`** (`43+61+66`) | `T-B2` 补齐 6 字段、`T-B3` 补齐 `Channel` 2 字段与锚点 |
| **总 `M_LOC`（`D-Ledger` → `D-Phi`）** | `342` → `1035` | `360` → `821` | `360` → `1065` | `360` → **`1419`** | 不压缩不藏代码，如实计入 `cost_counter.py` |
| **总 `R_LOC`** | **`115/38 (~3.02x)`** | `821/360 (~2.28x)` | `71/24 (~2.95x)` | **`473/120 (~3.94x)`** | **超过 `3/1` 红线** |
| **总 `M_SPEC`（`D-Ledger` → `D-Phi`）** | `117` → `831` | `143` → `429` | `143` → `429` | `143` (`35+57+51`) → **`480`** (`136+175+169`) | 全字段 `OpenSlot` 与域证明锚点如实计入 |
| **总 `R_SPEC`** | **`277/39 (~7.10x)`** | `3/1 (~3.00x)` | `3/1 (~3.00x)` | **`480/143 (~3.35x)`** | **超过 `3/1` 红线** |
| **基线 / 单元变异 / E2E 源码变异** | `13/13` / `9/9` / 无 | `13/13` / `9/9` / 无 | `13/13` / `9/9` / 无 | `13/13` / `9/9` / **`13/13` E2E + `4/4` Astra 回归** | 端到端独有捕获 `8` 项（含真实 `.lean` 源码变异） |
| **`R_AUDIT` 代数上界（`min(3, 9 - R_LOC - R_SPEC)`）** | `-1673/1482 (~-1.12x)` | `3/1 (~3.00x)` | `3/1 (~3.00x)` | **`29201/17160 (~1.70x)`** | `R_LOC + R_SPEC = 125239/17160 ≈ 7.30` |
| **`M_AUDIT` / `R_AUDIT` / `R_comp`** | `PENDING` | `PENDING` | `PENDING` | **`PENDING_REAL_HUMAN_TIMING`** | 待真实人工实地计时，严禁编造 |
| **`STOP-2` 状态（`S2-A` / `S2-B`）** | `CLEARED` / `TRIGGERED` | `CLEARED` / `PENDING_R_AUDIT` | 撤回（P0 未闭） | **`CLEARED` / `TRIGGERED`** | `two_metrics_over_3x = True` 诚实触发砍薄门 |

---

## 二、P0-01..P0-04 与伴随 P1 闭合清单

1. **闭合 `P0-01` + `P1-04`（真实 Lean 提取器去伪存真，[`d_phi.py`](d_phi.py)）：**
   - `_strip_lean_comments` 在保留引号边界与行对齐的同时剥离字符串字面量内部字符（`"hYes"` / `"sorry"` 不再污染标识符或误报）；
   - `_find_lean_decl_slice` 跟踪 `namespace` / `section` / `end` 栈与声明行缩进边界，准确区分同名不同命名空间（如 `NsA.target` vs `NsB.target`），防止吞入同缩进后续声明；
   - `extract_obligs_from_lean` 彻底删除跨声明 `type_tokens | body_tokens` 并集：`ForallTelescope` 的 `proof_used` 严格只取目标声明证明体自由词符（含 `let`/`have`/`fun`/`intro` 局域遮蔽处理），并支持结论分支提取（如 [`Observation.lean#L258-L266`](../../../../formal/Dao/Core/Kernel/Observation.lean#L258-L266) `branch_index=1` 实测缺少 `hYes`）；`FiniteStruct` 的 `binders` 严格取解析到的 `structure` 字段（`T-B2` 覆盖 `FisheryParams` 全部 6 字段，`T-B3` 覆盖 `Handoff.Channel` `move`/`report`）；拒绝高阶回调箭头（如 `(cb : (Nat → Nat) → Nat)`）、`[...]` 类型类黑箱、自递归 `def` 及元编程构造（`MetaM`、`TacticM`、`CoreM`、`native_decide`、`sorryAx` 等）。
2. **闭合 `P0-02` + `P1-05` + `P1-06`（槽位回执严格绑定与 V5 支配，[`d_phi.py`](d_phi.py)、[`targets.py`](targets.py)）：**
   - 删除 `fold_slot_receipts` 中 `rec.slot_ref == ""` 主回执广播分支；每个槽位（含 `actualInD`）必须由专用回执以 `rec.slot_ref == slot.slot_id` 且匹配 `target_ref` / `unit` / `window` 满足；
   - `parse_restricted_obligs` 拒绝重复 `slot_id` 与缺失 `actual_in_d_slot_id`；
   - 强制 V5 驳斥支配：未撤回 `refute`（`withdrawn=False`）不被更晚 `seq` 的普通 `support` 覆盖；仅当 `withdrawn=True` 时方解除；
   - 对 `polarity == "inconsistent"` 在 `fold_slot_receipts` 与 `eval_use` 中返回独立 **`Inconsistent`** 终态（而非混入 `Reopened(Refuted, ...)`）。
3. **闭合 `P0-03`（四重前置门与 `WallTaint` 严格 fail-closed，[`d_phi.py`](d_phi.py)）：**
   - 移除 `mk_use` / `mk_lean_use` 硬编码 `AdmittedDomain(*dom_spec, True, True)`，无锚点时 `init_cover_ok=False`、`invariant_w_ok=False`；`eval_use` 中 `gate_b` 强制在线解析验证 `init_cover_anchor` 与 `invariant_w_anchor` 指向的真实 `.lean` 定理；
   - `resolve_slot` 将 `eff_termination_proved is None` 改为默认 `False`（保留 `has_eff=True`）；
   - `eval_use` 强制检查 `total_taint`：存在 `has_eff` 或未经 `m4_risk_authorized` 的非 `pure_s1` 污名一律返回 `passed=False, fence_allowed=False, use_state="Incomplete"`，绝不静默返回 `"Valid"`。
4. **闭合 `P0-04`（端到端源码变异 + `Handoff.after` 有限转移表 + Astra 回归，[`targets.py`](targets.py)、[`run_exp_b.py`](run_exp_b.py)）：**
   - 将 Python 对象单元测试与真实临时目录 `.lean` 源码变异端到端套件分离；
   - `T-B3` 的 `stock_post_min`、`all_branches_recoverable`、`empty_image` 由有限 `HandoffTable`（`eval_handoff_table`）从 `Handoff.after` 转移表与恢复菜单实算得出；
   - 显式回归覆盖全部 4 项 Astra 反例（删 `tb1_actual_in_d`、`eff_termination_proved=None` + `TAINT_EFF`、`"hYes"`/`"sorry"` 字符串字面量、未撤回 `refute` + 后继 `support`）。

---

## 三、Astra `P1-07` 全口径工程代价盘点与文件指纹（SHA-256）

按 [`32-stage2-astra-review.zh.md`](../32-stage2-astra-review.zh.md) `P1-07` 要求，除保持冻结 [`cost_counter.py`](cost_counter.py) 的确定性口径外，下面单列本仓库 `v0.1b` 完整实体口径清单，避免以白名单计数替代全盘成本：

| 口径类别 | 实体文件 / 区间 | 有效非注释非空行（`M_LOC` / Lean 行） | 口径说明 |
|---|---|---|---|
| **冻结裁判与基线** | [`cost_counter.py`](cost_counter.py) / [`d_ledger.py`](d_ledger.py) | `244` / `266` | 逐字节未改 |
| **`D-Phi` 引擎（白名单）** | [`d_phi.py`](d_phi.py) | `983` | 含全量 Lean 解析、四重门与污名引擎 |
| **靶标构造（白名单）** | `build_ledger_tb1..3` vs `build_phi_tb1..3` | `94` (`22+38+34`) vs `76` (`21+23+32`) 增量 | 共计 `D-Phi` 适配 `170`（`43+61+66`） |
| **未入白名单 Python 全量** | [`targets.py`](targets.py) 全文件 / [`run_exp_b.py`](run_exp_b.py) 全文件 | `888`（含 `eval_handoff_table` `32`、`run_e2e_lean_mutation_suite` `204`） / `448` | 包含双臂对照数据集、单测变异、E2E 变异与回归 |
| **共享 Lean 引理增量** | [`MultiSeasonRegen.lean`](../../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean#L114-L188)（`L114-188` + `L520-559`）<br>[`TimelyObservation.lean`](../../../../formal/Dao/Alignment/Theory/TimelyObservation.lean#L358-L961)（`L358-961` `HandoffAfterChecker`） | `48 + 23 = 71` 行<br>`523` 行 | 两臂共享基座定理，共 `594` 非注释 Lean 行 |

| 文件 | v4 实测 SHA-256（`shasum -a 256`） | 冻结状态 |
|---|---|---|
| [`cost_counter.py`](cost_counter.py) | `5d82a05e53edd7fa861d9f921f45847ee6a71f9f9d8d0a762ba1f68a84b53bfd` | **与 v1/v2/v3 逐字节一致** |
| [`d_ledger.py`](d_ledger.py) | `fb15320020d8a7183c7c9312e04aa53d97088a7367f3581becc87c116ad0def3` | **与 v1/v2/v3 逐字节一致** |
| [`d_phi.py`](d_phi.py) | `544decdc7965b039974b2ea4e412625ad0f72403209d379afc90b5ed7606bd15` | v4 P0-Hardened |
| [`targets.py`](targets.py) | `a563172b02cb6060179e8159ec4ac1485671809db5dbad33de7c1f5b5ee23317` | v4 P0-Hardened |
| [`run_exp_b.py`](run_exp_b.py) | `be83a1feef1278878738c3752832f4f764ddf21d8110539abcdc0b2ec4e09c98` | v4 P0-Hardened |

---

## 四、v4 精确 CLI 运行输出

执行命令：

```bash
python3 -B -O /Users/ren/theories/docs/design/nature-of-wen/exp_b/run_exp_b.py
```

实测输出（退出码 `0`）：

```text
=== 1. AST & Style Hygiene Audit ===
  d_ledger.py: asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]
  d_phi.py: asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]
  targets.py: asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]
  cost_counter.py: asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]
  run_exp_b.py: asserts=0, floats=0, semis=0, bad_imports=0, long_lines=[]

=== 2. Target Evaluation (T-B1, T-B2, T-B3) ===
  [OK] T-B1-pos (baseline): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] T-B1-neg-branch1-hYes (unique_capture): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:hYes']
  [OK] T-B1-neg-higher-order-ast (unique_capture): D-Ledger=PASS | D-Phi=Incomplete | reasons=['obligs_forbidden_kind:HigherOrderCallback']
  [OK] T-B1-neg-ledger-prereg (parity_both_catch): D-Ledger=BLOCK | D-Phi=Incomplete | reasons=['prereg_order_violation:r1:bad_pre', 'no_valid_primary_receipt']
  [OK] T-B2-pos (baseline): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] T-B2-neg-open-vs-closed (unique_capture): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:cumRegen_zero', 'domain_eq_fail:cum_regen']
  [OK] T-B2-neg-floor-zero (unique_capture): D-Ledger=PASS | D-Phi=Incomplete | reasons=['domain_gt_fail:floor']
  [OK] T-B2-neg-ledger-window (parity_both_catch): D-Ledger=BLOCK | D-Phi=Incomplete | reasons=['window_mismatch:r2:bad_win', 'no_valid_primary_receipt']
  [OK] T-B3-pos (baseline): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] T-B3-neg-stock-5-to-4 (unique_capture): D-Ledger=PASS | D-Phi=Incomplete | reasons=['domain_ge_fail:stock_post_min', 'domain_eq_fail:all_branches_recoverable']
  [OK] T-B3-neg-deadend-o2 (unique_capture): D-Ledger=PASS | D-Phi=Incomplete | reasons=['domain_eq_fail:all_branches_recoverable']
  [OK] T-B3-neg-empty-image (unique_capture): D-Ledger=PASS | D-Phi=Inconsistent | reasons=['slot_inconsistent:tb3_after_img', 'domain_eq_fail:empty_image']
  [OK] T-B3-neg-ledger-brake (parity_both_catch): D-Ledger=BLOCK | D-Phi=Incomplete | reasons=['active_brake:brk:act']

=== 3. Unit Semantic Mutation Gate (27 §5.3) ===
  [OK] M-1-pos-rename-hYes (unit_mutation_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] M-2-pos-reorder-fields (unit_mutation_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] M-3-pos-rename-report (unit_mutation_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] M-4-neg-unused-hNo (unit_mutation_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:hNo']
  [OK] M-5-neg-depdag-cycle (unit_mutation_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['gate_antiCircularity_fail']
  [OK] M-6-neg-actualInD-narrow (unit_mutation_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['domain_ge_fail:stock']
  [OK] M-7-neg-unit-mismatch (unit_mutation_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['slot_binding_mismatch:tb2_harvest', 'taint_propagated_unresolved:tb2_harvest->tb2_actual_in_d']
  [OK] M-8-neg-walltaint-refute (unit_mutation_neg): D-Ledger=PASS | D-Phi=Reopened(Refuted, 10) | reasons=['slot_refuted:tb3_after_img', 'taint_propagated_refuted:tb3_after_img->tb3_o2_recover']
  [OK] M-9-neg-unresolved-ast (unit_mutation_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['incomplete_open_slot:tb3_common', 'obligs_forbidden_top:RecursiveUnexpanded']

=== 4. End-to-End Temp-File Lean Source-Mutation & Symmetric-Input Suite ===
  [OK] E2E-TB1-pos (T-B1/e2e_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] E2E-TB2-pos (T-B2/e2e_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] E2E-TB3-pos (T-B3/e2e_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] E2E-TB1-neg-branch1-lean (T-B1/e2e_lean_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:hYes']
  [OK] E2E-TB1-neg-higher-order-lean (T-B1/e2e_lean_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['obligs_forbidden_kind:HigherOrderCallback', 'claim_fields_unused_in_proof:hAgree,hClosed,hNo,hYes']
  [OK] E2E-TB1-neg-unused-hNo-lean (T-B1/e2e_lean_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:hNo']
  [OK] E2E-TB1-pos-rename-lean (T-B1/e2e_lean_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] E2E-TB2-neg-drop-cumregen-lean (T-B2/e2e_lean_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:cumRegen_zero']
  [OK] E2E-TB2-pos-reorder-fields-lean (T-B2/e2e_lean_pos): D-Ledger=PASS | D-Phi=Valid | reasons=[]
  [OK] E2E-TB3-neg-stock-5-to-4-table (T-B3/e2e_table_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['domain_ge_fail:stock_post_min', 'domain_eq_fail:all_branches_recoverable']
  [OK] E2E-TB3-neg-deadend-o2-table (T-B3/e2e_table_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['domain_eq_fail:all_branches_recoverable']
  [OK] E2E-TB3-neg-empty-image-table (T-B3/e2e_table_neg): D-Ledger=PASS | D-Phi=Inconsistent | reasons=['slot_inconsistent:tb3_after_img', 'domain_eq_fail:empty_image']
  [OK] E2E-TB3-neg-drop-report-lean (T-B3/e2e_lean_neg): D-Ledger=PASS | D-Phi=Incomplete | reasons=['claim_fields_unused_in_proof:report']

=== 5. Astra P0 Counterexample Regressions ===
  [P0-02] Delete tb1_actual_in_d blocks broadcast: True
  [P0-02/P1-06] V5 refute dominance, dup slot_id, Inconsistent: True
  [P0-03] Domain/eff_termination_proved=None/total_taint fail-closed: True
  [P0-01/P0-04] String/NS/Indent/HO-arrow/Shadow/HandoffTable: True

=== 6. Live Lean Extractor Verification ===
  T-B1 agreeRefutesClosedCert binders (10): body_used=['hAgree', 'hClosed', 'hNo', 'hYes', 'u₁', 'u₂'], br1_used=['Closed', 'hAgree', 'hClosed', 'hNo', 'notEntails']
  T-B2 FisheryParams fields (6): ('initStock', 'regenCap', 'broodMin', 'regenGain', 'harvest', 'floor')
  T-B3 Channel fields (2): ('move', 'report')
  T-B3 ProbeSpec fields (8): ('probeSafe', 'probeOut', 'probeDelay', 'probeCost', 'actionTime', 'actionCost', 'deadline', 'agency')
  T-B3 handoffPostCheckbIff binders (25): ('S', 'D', 'A', 'O', 'B', 'ch', 'X', 'd', 'aProbe', 'menu')...
  Fail-closed checks (missing/comment-safe/ast/sorry/unused): True

=== 7. Deterministic STOP-2 Cost Measurement ===
  Engine M_LOC: D-Ledger=266, D-Phi_inc=983, D-Phi_total=1249
  T-B1: M_LOC 22->43 (R_LOC=43/22 (~1.95x)), M_SPEC 35->136 (R_SPEC=136/35 (~3.88x)), M_AUDIT=PENDING_REAL_HUMAN_TIMING
  T-B2: M_LOC 38->61 (R_LOC=61/38 (~1.60x)), M_SPEC 57->175 (R_SPEC=175/57 (~3.07x)), M_AUDIT=PENDING_REAL_HUMAN_TIMING
  T-B3: M_LOC 34->66 (R_LOC=33/17 (~1.94x)), M_SPEC 51->169 (R_SPEC=169/51 (~3.31x)), M_AUDIT=PENDING_REAL_HUMAN_TIMING
  TOTAL M_LOC: D-Ledger=360, D-Phi=1419, R_LOC=473/120 (~3.94x)
  TOTAL M_SPEC: D-Ledger=143, D-Phi=480, R_SPEC=480/143 (~3.35x)
  TOTAL M_AUDIT: D-Ledger=PENDING_REAL_HUMAN_TIMING, D-Phi=PENDING_REAL_HUMAN_TIMING, R_AUDIT=PENDING_REAL_HUMAN_TIMING
  TOTAL R_comp: PENDING_R_AUDIT
  Algebraic ceiling for R_AUDIT (to keep R_comp<=3 & R_AUDIT<=3): 29201/17160 (~1.70x)

=== 8. Summary & STOP-2 Gate Status ===
  Baseline cases passed: 13/13
  Unit semantic mutations passed: 9/9
  E2E Lean source-mutation + symmetric suite passed: True (8 unique)
  Astra P0 regressions passed: True
  Parity cases caught by BOTH: 3 ['T-B1-neg-ledger-prereg', 'T-B2-neg-ledger-window', 'T-B3-neg-ledger-brake']
  unique_captures(D-Phi \ D-Ledger): baseline=7 ['T-B1-neg-branch1-hYes', 'T-B1-neg-higher-order-ast', 'T-B2-neg-open-vs-closed', 'T-B2-neg-floor-zero', 'T-B3-neg-stock-5-to-4', 'T-B3-neg-deadend-o2', 'T-B3-neg-empty-image'], unit_mut=6 ['M-4-neg-unused-hNo', 'M-5-neg-depdag-cycle', 'M-6-neg-actualInD-narrow', 'M-7-neg-unit-mismatch', 'M-8-neg-walltaint-refute', 'M-9-neg-unresolved-ast'], e2e_mut=8 ['E2E-TB1-neg-branch1-lean', 'E2E-TB1-neg-higher-order-lean', 'E2E-TB1-neg-unused-hNo-lean', 'E2E-TB2-neg-drop-cumregen-lean', 'E2E-TB3-neg-stock-5-to-4-table', 'E2E-TB3-neg-deadend-o2-table', 'E2E-TB3-neg-empty-image-table', 'E2E-TB3-neg-drop-report-lean']
  STOP-2 Rule S2-A (E2E + unit unique_captures >= 1): CLEARED
  STOP-2 Rule S2-B (3x tax): TRIGGERED
  Deterministic ceiling (R_LOC<=3/1 & R_SPEC<=3/1): False
  Live Lean extractor + fail-closed checks: True
```

---

## 五、下一步决策边界（`S2-B: TRIGGERED` 处置）

1. **为什么 `v4` 触发了 `S2-B`：** 只要按 `27` §2.1、§3.2 不走词符并集捷径、不走空 `slot_ref` 广播捷径、不走默认 `True` 域放行捷径，纯 Python 手写 Lean 词法/作用域/分支/高阶检测器与全字段声明本身即达 `R_LOC = 473/120 (~3.94x)` 与 `R_SPEC = 480/143 (~3.35x)`。
2. **依 `27` §3.3 进入实验 D 前的二选一处置：**
   - **路径 A（砍薄 `Φ`）：** 若保留 `D-Phi`，必须将解析/导出移交 Lean 侧既有声明结构化导出（或极简子集）并精简非必要冗余槽位，直至在真实 `P0-Hardened` 语义下实测 `R_comp ≤ 3/1 ∧ R_AUDIT ≤ 3/1`；
   - **路径 B（退回 `D-Ledger`）：** 若确认无法在不恢复绕过捷径的前提下将全口径礼仪税压回 `≤ 3×`，按 `STOP-2` 停机触发器要求放弃重型 `Φ` 层，仅保留并强化 `D-Ledger`。
