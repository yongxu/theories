# L4 Lock A 解耦与运行时到 `Refinement.lean` 对应边界说明

> **定位：** 记录 `L4`（[`mirror/wen4_bridge.py`](../../mirror/wen4_bridge.py)）对 `(C)` 待退役组件 `wen4_compiler_stage2.wasm` 的运行期解耦方案、独立 `#![no_std]` Rust→`wasm32-unknown-unknown` 微核 [`wen/crates/daoli-verdict-wasm`](../../wen/crates/daoli-verdict-wasm/src/lib.rs) 的精确语义与契约，以及与 [`formal/Dao/Alignment/Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean) 之间严格不夸大的对应边界（遵循 [`DE-30`](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）。

---

## 一、解耦动机与前后架构对比

依据 [`30-wen4-vs-v5-disposition.zh.md`](nature-of-wen/30-wen4-vs-v5-disposition.zh.md#L29)，`mirror/wen4_bridge.py` 原先虽属 `(A)` 类现役双 WASM 门禁，但 **Lock A** 在运行期依赖 `(C)` 组编译器 `wen4_compiler_stage2.wasm`（由 `daoli-wen4-exec` 从含静默丢弃子句债务的 `wen4-compiler/` 自举生成）现场编译内联 `WEN4_VERDICT_KERNEL_SOURCE`，导致 `(C)` 组组件 `wen4-kernel/`、`wen4-compiler/` 与 `daoli-wen4-exec` 无法安全退役。

本次解耦将 Lock A 迁出 `(C)` 编译器动态编译链，改由独立、零外部 crate 依赖的 `#![no_std]` Rust→`wasm32-unknown-unknown` 微核承担：

| 维度 | 解耦前（`LIVE_DUAL_WASM_SEED_AND_STAGE2`） | 解耦后（`LIVE_DUAL_WASM_SEED_AND_VERDICT`） |
|---|---|---|
| **Lock A 引擎** | `wen4_compiler_stage2.wasm` 运行期编译 `WEN4_VERDICT_KERNEL_SOURCE` | [`daoli_verdict_wasm.wasm`](../../wen/crates/daoli-verdict-wasm/src/lib.rs)（`29,207` B，`0` imports，`0` floats，严格 4 导出缓冲 ABI：`memory`、`daoli_alloc`、`daoli_reset`、`daoli_invoke`） |
| **Lock B 引擎** | `daoli_seed_wasm.wasm` `Op 10`（`.wen4` `闻曰` S2/U 墙、`立先序曰` 写图、`判隔曰` BFS 可达性） | 保持不变（`daoli_seed_wasm.wasm` `Op 10`），继续与 Lock A 交叉共识核验 |
| **静默丢弃子句** | 经由 `(C)` `wen4-compiler` / `daoli-wen4-exec` 编译路径 | **0 静默丢弃**：Rust 纯函数逐条实现 17 项位掩码判决、`WriteClosure` / `AirGapCut` 与 `WireNodeCert` 校验 |
| **失败闭锁** | 缺 `stage2` 或传 `stage1` 时 fail-closed | 缺 `daoli_verdict_wasm.wasm`（即使现场同时存在 `stage1` 与 `stage2`）、传 `stage1`（含符号链接）或传非 4-导出 ABI 的旧 `stage2` 一律 fail-closed |
| **槽位上限** | `_NODE_CLAUSE_SLOTS = 50`（防模数混叠） | Python 与 Rust 双侧均对 `clauses.len() > 50` fail-closed（`CLAUSE_SLOT_OVERFLOW`） |

---

## 二、`daoli-verdict-wasm` 微核结构与运行时契约

微核位于 [`wen/crates/daoli-verdict-wasm/`](../../wen/crates/daoli-verdict-wasm/Cargo.toml)（已在 [`wen/Cargo.toml`](../../wen/Cargo.toml) 登记为 workspace member），无任何第三方 `[dependencies]`，在 `wasm32-unknown-unknown` 目标下启用 `#![no_std]` + `RequestArena` 分配器，主机侧由 [`wen/runtime/daoli_host.mjs`](../../wen/runtime/daoli_host.mjs) 的 `validateContractModule(..., { strictExports: true })` 执行 `WebAssembly.validate`、`scanZeroFloatWasm`、0-import 与 4-export ABI 校验：

1. **[`src/verdict.rs`](../../wen/crates/daoli-verdict-wasm/src/verdict.rs)**：逐一实现 `WEN4_VERDICT_KERNEL_SOURCE` 中的全部 17 个纯自然数/位掩码函数（`dominant_target_idx` / `求主靶`、`dominant_effect_idx` / `求主效`、`initial_verdict` / `核初判`、`eval_airgap_cut` / `核隔界切`、`clause_hit_mask` / `核单条命中掩`、`clause_refuted_mask` / `核单条排斥掩`、`eval_clause_verdict` / `核单条足迹`、`combine_verdict` / `合判`、`combine_airgap` / `合隔界`、`combine_mask` / `合掩`、`eval_proposal_abstain` / `核单条提案判`、`combine_proposal_verdict` / `核提案合判`、`clause_edge_mask` / `核单条写边掩`、`write_closure_step` / `核写闭步`、`backward_shield_step` / `核逆闭步`、`edge_does_not_cross` / `核单边不越`、`bitmap_airgap_ok` / `核位图隔界`）。
2. **[`src/wire_cert.rs`](../../wen/crates/daoli-verdict-wasm/src/wire_cert.rs)**：实现与 [`Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean#L1028-L1078) 对应的 `WireNodeCert` 可计算谓词（`bit_at`、`masks_disjoint_bits`、`all_backward_closed`、`check_cut_mask`、`check_no_policy_to_shield_edge`、`check_taint_path`），并在 `u64` 位宽下对 `num_nodes > 64` 显式 fail-closed（返回 `false`）。
3. **[`src/json.rs`](../../wen/crates/daoli-verdict-wasm/src/json.rs)**：零依赖 `#![no_std]` 整数/布尔/数组/对象解析器与无 `core::fmt` 十进制输出器；在解析边界直接拒绝任何浮点语法（`.`、`e`、`E`）与负数（`ZERO_FLOAT_VIOLATION` / `JSON_NEGATIVE_OR_FLOAT_FORBIDDEN`）。
4. **[`src/lib.rs`](../../wen/crates/daoli-verdict-wasm/src/lib.rs)**：暴露 `OP_EVAL_VERDICT = 1`、`OP_CHECK_WIRE_CERT = 2`、`OP_KERNEL_INFO = 3`、`OP_CALL_SCALAR = 4`。其中 `Op 1` 在 Rust 内部独立推导 `derived_wire_edges`、全部 4 组 `WriteClosure` / `AirGapCut`（`tainted_boundary`、`protected_write`、`hard_combined`、`tainted_write`）并附带 `wire_cert_cut_mask_ok` 与 `wire_cert_taint_path_ok`，由 [`_check_dual_lock_consensus`](../../mirror/wen4_bridge.py) 校验其与 `cut_intact` 及 Lock B `daoli_seed_wasm.wasm` 的双向一致性。

### 覆盖与兼容策略（`mirror/wen4_bridge.py`）

- 保留既有参数名 `compiler_wasm_path` 与环境变量 `DAOLI_WEN4_COMPILER_WASM` 的调用兼容性（供 [`mirror/receipt_adapters.py`](../../mirror/receipt_adapters.py) 等未改调用方透传），并新增主参数 `verdict_wasm_path` 与环境变量 `DAOLI_VERDICT_WASM`。
- 任何基准名或解析后符号链接目标包含 `stage1` 的显式覆盖一律以 `stage1_compiler_override_forbidden` 失败闭锁；旧 `(C)` `wen4_compiler_stage2.wasm` 因不满足 `daoli_verdict_wasm` 的 4-导出缓冲 ABI，亦被 `validateContractModule(..., { strictExports: true })` 拒绝；缺失 `daoli_verdict_wasm.wasm` 时以 `daoli_verdict_wasm_missing` 失败闭锁，绝不回退静态子串检查。
- 维持 `mirror/wen4_bridge.py` 纯 Python 3.11+ 标准库、零浮点、零裸 `assert` 及 FW2 不泄露 `Dao.` 锚点的约束。

---

## 三、与 `Refinement.lean` 的对应边界（严禁夸大，`DE-30`）

1. **已建立的对应（运行期可执行对齐与黄金向量互验）：**
   - `daoli-verdict-wasm` 的 `WireNodeCert` 谓词（`check_cut_mask`、`check_taint_path`）与 [`Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean#L1028-L1078) 中的 `WireNodeCert`、`checkCutMask`、`checkTaintPath` 在有限节点上界（`num_nodes <= 64`，实际受 `_NODE_CLAUSE_SLOTS = 50` 约束为 `<= 55`）下逐谓词对齐。
   - 经 `Op 2`（`OP_CHECK_WIRE_CERT`）在活体 `daoli_verdict_wasm.wasm` 上直接复验 `Refinement.lean` 的 `goldenWireCert`（`numNodes = 4, anchor = 2, policyMask = 3, shieldMask = 12, edges = [(0, 1), (3, 2)]`）及其 4 类越界/跨界/非逆向封闭/掩码重叠反例。
   - 经 `Op 1` 对所有实时生成的 4 组 `wire_cuts` 验证 `cut_intact == wire_cert_cut_mask_ok == wire_cert_taint_path_ok`，在运行期同步落实 [`Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean#L1092-L1117) `cutMaskAndTaintPathMutex` 所刻画的有限图互斥性质。
2. **明确未证与不可宣称的边界（`formal_runtime_to_lean_refinement_proved = False`）：**
   - **不存在从编译后 Rust→WASM32 机器码到 `Refinement.lean` 的机器核验精化证明：** 当前通过单测、黄金向量与双锁共识检验的，是算法与线格式契约的运行期一致，而不是形式化编译器/WASM 语义等价定理。
   - **上游自然语言与工具调用提取仍在 Python：** [`mirror/sketch_bridge.py`](../../mirror/sketch_bridge.py) 将文本/动作提升为 `WriteFootprint` 的前端过程不在 WASM 也不在 Lean 证明边界内；如 [`Refinement.lean`](../../formal/Dao/Alignment/Refinement.lean#L1242-L1256) `certifiedStepAllowSound` 所注，形式健全性始终相对于输入数据结构本身成立，无法代替外部提取保真（`验 ⊭`、`独 ⊭`）。
   - **有界图假设：** `daoli_verdict_wasm.wasm` 使用 `u64` 位图编码，仅支持 `<= 50` 条子句（`<= 55` 节点，硬上限 `64`）；超过上限即 fail-closed（`CLAUSE_SLOT_OVERFLOW`），不宣称对无界 `Nat` 图普适。

---

## 四、退役 `(C)` `wen4-kernel` / `wen4-compiler` / `daoli-wen4-exec` 的剩余事项

本次工作解除了 `mirror/wen4_bridge.py` 对 `wen4_compiler_stage2.wasm` 的唯一运行期阻塞依赖；真正将 `(C)` 组目录移入 `wen/history/` 并解除构建前，仍须在独立退役收尾步骤中完成以下事项（均超出本任务只读/所有权边界，留待后续协调推进）：

1. **未改消费端与展示标签清理：**
   - [`mirror/receipt_adapters.py`](../../mirror/receipt_adapters.py#L644) 及其对应单测断言（[`mirror/tests/test_thermometer.py`](../../mirror/tests/test_thermometer.py#L392)、[`mirror/tests/test_shengsheng_thermometer.py`](../../mirror/tests/test_shengsheng_thermometer.py#L2842)）仍写有展示字符串 `checker="wen4_compiler_stage2.wasm + daoli_seed_wasm.wasm"`（属 `@l10-checker` 边界），后续需按实际引擎名同步更新。
2. **构建打包与 CI 接榫：**
   - [`.github/workflows/ci.yml`](../../.github/workflows/ci.yml) 与 [`wen/web/copy_wasm.mjs`](../../wen/web/copy_wasm.mjs) 需将 `-p daoli-verdict-wasm` 纳入标准 Dual-WASM 构建/分发清单，并在归档 `(C)` 后移除 `emit_wen4_dist` / `verify_stage2_stage3.mjs` 的主线强门。
3. **退役门禁与账本同步：**
   - 依 [`30-wen4-vs-v5-disposition.zh.md`](nature-of-wen/30-wen4-vs-v5-disposition.zh.md#L89-L95) 在阶段末依次执行 `python3 -B -O wen/scripts/retirement_inventory.py --check --oracles wen/spec/gate_oracles.json --with-tests`、`wen/scripts/cutover_verify.py`（含 `--with-lean`、`--with-cargo`）、[`run_wen4_all.mjs`](../../wen/tests/run_wen4_all.mjs) 与 `./lakew test`，并在主干同步更新 [`docs/LOOP.md`](../LOOP.md) 中 `L3`/`L4` 状态（同步迁移或封存 [`wen/spec/gate_oracles.json`](../../wen/spec/gate_oracles.json) 中 `(C)` 路径）。
