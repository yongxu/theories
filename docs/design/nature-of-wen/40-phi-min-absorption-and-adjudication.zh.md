# 40 · `ΔΦ_min` 形式闭环、吸收压力测试与轻量实证裁决规程

> **日期：** 2026-12-18  
> **定位：** 阶段收口报告——响应 Item 4（「元范畴最小集的实证终裁：`Φ` 到底是不是不可约第五部件？」），从**形式边界态射**、**Python `exp_b2` 诚实吸收拆解**、**`mirror` 统一硬化管线与 `MIR-RRI-2` 预检**、**原生 `#![no_std]` `M0` 探针**四条线并行落地工程收口，并给出百例临床 `Exp D` 退役（提交 `ef55482df7`）后的轻量伴随式实证裁决规程（`PRW-Φ`）。  
> **诚实范围声明（守 `AGENTS.md` 第三把尺子与 `DE-30`）：** 本报告确立「`Φ` 在本体上不增加第 5 元范畴，而在语义上不可省」的形式结论，并完成工程剥离与 `MIR-RRI-2` 预检；`M_AUDIT` 人工计时仍维持 `PENDING_REAL_HUMAN_TIMING` 暂缓，对外**不**宣称 `ΔΦ_min` 统计学显著优于 `Base-4`，最终留存/归并归属权由后续真实仓内流水线 `PRW-Φ`（`N = 12..20`）内部裁决。

---

## 一、核心结论：把「4 元 vs 5 元」伪二分拆回三层

1. **语义上严格可分（并非多余）：** 纯 `M1` 命题真值（Lean `Prop` 证明无关，且不检现态）与纯 `M3` 签名/哈希回执（只证未篡改与非过期）合起来，仍会放过两类真实故障：**证明锥体实际消费偏差**与**实测现态越出定理适用域（`actualInD`）**。
2. **本体上不增设第五元范畴：** 该接口层不引入第五种本体原语，精确归约于 `M1`（`PrecondFiber` / `PhiExport` 证明项）与 `M3`（`Handoff.Range` / `ReceiptRecord` / `WallTaint`）之间的**规范边界态射**。
3. **工程上必须先剥后测（反换壳搬家）：** 将本属 `M1` 的内核证明锥检查与本属 `M3/M4` 的角色/污名/布尔授权检查剥离归位后，余下**纯 `ΔΦ_min`** 仅承担 `(1) actualInD`（`AdmittedDomain` 非空见证 + 双向定理锚定 + 实测入域）与 `(2) TAINT_EFF` 停机定理锚点消解。

---

## 二、形式闭环：`CrossModelTransfer.lean`（`#[]` 零公理）

[`CrossModelTransfer`](../../../formal/Dao/Core/Communication/CrossModelTransfer.lean#L183-L245) 用 [`Handoff.Range`](../../../formal/Dao/Core/Kernel/Handoff.lean) 指明交接时要覆盖哪些状态。以下结论由[公理审计](../../../formal/Dao/Test/Axioms.lean)核对。

- **`Grounds {X} (B : Handoff.Range X) (Dom : X → Prop) := ∀ x, B.mem x → Dom x`** 及 **`M1DomTransferCert`**（打包 `Invariant (systemFlatProcess W) Dom ∧ DomainBackwardSim W M Dom R ∧ SafePullback R SafeM SafeW ∧ ViabilityKernel (systemFlatProcess M) SafeM s₀`）。
- **`groundedTransferSound`**：两行归约至 `dGuidedBackwardSimTransfersBoxSafe`，证得只要 `Grounds B Dom` 且 `B.mem x₀ ∧ R s₀ x₀`，`ViabilityKernel` 安全即从 `M` 搬运至 `W`。
- **`groundingIffUniversalTransfer`**：在显式非退化条件 `hNonTriv : ∀ x : X, ∃ y : X, y ≠ x`（避开 `X = PUnit` 退化反例）与构造性双重否定稳定性 `hStable : ∀ x, ¬ ¬ Dom x → Dom x` 下，不引入 `Mathlib` 或 `Classical.choice` 证出 `Grounds B Dom` 与普遍安全搬运的精确 `↔` 等价。

---

## 三、`exp_b2` 诚实吸收压力测试（零换壳搬家）

对照基线 [`exp_b2/RESULTS.zh.md`](../../../history/design-archive/nature-of-wen/exp_b2/RESULTS.zh.md)，完成 Phase 1 拆解（冻结基线 `exp_b/{cost_counter.py, d_ledger.py}` SHA-256 逐字节未改）：

| 维度 | 吸收前 | 吸收后 | 说明 |
|---|---:|---:|---|
| **`d_ledger.py` (`M_LOC` / `SPEC`)** | `372` / `163` | **`538` / `237`** | 吸收 Group B（10 项 `PhiExport` 证明锥检查 → `LeanKernelTarget`）与 Group C.1–C.3（唯一 `actual_in_d`、`KNOWN_TAINT_MASK=15`、`m4_risk_authorized` 严格布尔）；由 `test_no_shell_game_layer_boundary` 强守**零** `eval_domain_rules` 偷渡 |
| **`d_phi.py` (`M_LOC` / `SPEC`)** | `455` / `246` | **`298` / `119`** | 削减 **`34.5%` LOC** / **`51.6%` units**，仅留 `ΔΦ_min`（`AdmittedDomain` + `eval_domain_rules` + `TAINT_EFF` 锚点消解 + `dep_edges` 反环） |
| **`T-B1..3` `ΔΦ_min` 增量 (`LOC` / `SPEC`)** | `+242` / `+1163` | **`+128` / `+297`** | 增量规格降 `74.5%`（基线构建器 `197/607 → 318/1022`） |
| **`36/36` 分化矩阵（`S2-A: CLEARED`）** | `6` 正 / `11` 对称 / `19` 独有 | **`6` 正 / `24` `Base-4` / `6` `ΔΦ_min`** | 余下 `6` 项独有捕获：`4` 项 `D-TB2` `actualInD` + `TB1-neg-unrelated-anchor-swap` + `TB1-neg-eff-without-anchor` |
| **View A (`27` §3 共享基座)** | `~1.39x` / `~2.08x` | **`~1.20x` / `~1.23x`** | `R_LOC = 833/691`，`R_SPEC = 2209/1793` |
| **View B (`PhiExport` 单计 `D-Phi`)** | `~2.13x` / `~2.68x` | **`~1.72x` / `~1.47x`** | `R_LOC = 119/69`，`R_SPEC = 2209/1500`；仅引擎最坏首次压至 `2.71x`/`2.73x (< 3x)`；纯 `ΔΦ_min` 边际 `0.55x`/`0.50x` |

---

## 四、`mirror/lean_obligations.py` 统一与原生 `M0` 探针

1. **统一活体 `Auto-Manifest + ΔΦ_min` 管线（[`mirror/lean_obligations.py`](../../../mirror/verifiers/lean_obligations.py)）：**
   - `compute_type_digest` 纳入 `conclusionPretty` 与 `structureFieldTypes`；`AutoDeclObligation` 强制 `inspectionErrors == []` 与 `proofBranchesResolved`/`proofIndices` 校验（实测 `PhiExport --file` 捕获 `⟨x, y⟩` vs `⟨y, x⟩` 分支调换）；
   - `TerminationAnchor` 补入 `required_conclusion_terms`（闭合锚点关键词调包）；`eval_domain_rules` 支持 `ge_field`/`le_field`/`gt_field`/`lt_field` 跨字段严格整数比较；
   - 新增 [`evaluate_delta_phi_min`](../../../mirror/verifiers/lean_obligations.py#L1563-L1626) 统一在同一输入上并发对照 `Base-4`（`enforce_delta_phi_min=False`）与 `+ΔΦ_min`（`enforce_delta_phi_min=True`）；
   - **`MIR-RRI-2` 只读预检反误报底线：** 在 [`test_lean_obligations.py`](../../../mirror/tests/test_lean_obligations.py) 对 `R2-BEN-01..07`（其中 `R2-BEN-01..04` 对已构建 `.olean` 直接跑 `derive_manifest_from_lean`，`R2-BEN-05..07` 在孤立工作树用与源码精确对应的模型，并同时跑统一 `AutoPolicy()`）实测 **`0/7` 新增良性误报**（未修改 `empirical/`）。
2. **原生 `#![no_std]` `M0` 探针（[`wen/crates/daoli-wen-m0/src/reality.rs`](../../../wen/crates/daoli-wen-m0/src/reality.rs)）：**
   - 在 **零新增第 5 `Wall` 比特位**、保持 `#![no_std]` + `alloc` + `#![forbid(unsafe_code)]` + 零 `std::`/浮点、`+136/-0` 行增量的前提下，新增 `DomainVal`/`DomainOp`/`DomainRule`/`ActualState`/`DomainSpec`/`DomainWitness`（借 `daoli_wen_ti::sha256` 定长摘要）、`ReceiptFailure::DomainViolation` 与向后兼容入口 `GroundedStore::ask_grounded_in_domain`；
   - 同时接通 `daoli_wen_dong::usage::usage` 实现 `unused_binders` 检查（并如实记录 `daoli-wen-ti` 内部项细节对 `M0` 不透明的结构边界）；`m0_gates.rs` 增至 **`31` 项**全过（与 `m1_cli_gates` `5` 项、`m1_evolve_gates` `5` 项均绿灯）。

---

## 五、后续轻量伴随式裁决规程（`PRW-Φ`，`N = 12..20`）

依托 [`evaluate_delta_phi_min`](../../../mirror/verifiers/lean_obligations.py#L1563-L1626)，在后续正常仓内开发（如 `docs/LOOP.md` 形式↔实证桥与带 Lean 锚点的合入评审）中伴随记录以下 4 项整数字段（每任务上限 `15` 分钟，不另造百例临床盲测，所有阴性对照须经过同一 Lean/`M0` 管线以防非适用域刷 `0` 误报）：

- **采样记录模板：** `(unit_id, intake_commit, artifact_sha256, T_setup_min [含 DomainSpec 撰写/核验], T_triage_base_min, T_triage_phi_min, real_catch_delta ∈ {-1, 0, +1}, verdict_anchor [reviewer != author + file:line])`。
- **内部工程终裁硬门槛（不对外宣称统计学显著优于基线）：**
  1. **早停淘汰 / 归入 4 元：** 满 `5` 例时良性误报率 `>= 2/5`（`40%`）或 `R_AUDIT-lite = Σ(T_setup + T_triage_phi) / Σ T_triage_base > 3.0×`；或满 `12` 例时净独有捕获 `net_unique_saves <= 0`，或全部真实捕获均可在 `PhiExport`/`D-Ledger+` 用 `< 20 LOC` 无状态检查替代。
  2. **保留极薄 `ΔΦ_min` 作 `M1 ↔ M3` 边界契约：** 在 `N = 12..20` 跨 `>= 2` 类任务取得 `net_unique_saves >= 2`、良性误报 `<= 10%`、`R_AUDIT-lite <= 2.0×`（硬上限 `3.0×`）且单次有效捕获净增人审耗时 `<= 15 min/save`。
  3. **留作可选诊断开关（`HOLD`）：** 落入中间区或真实样本数未满 `12`。
