# L4 治理步进器 `GovExec` 自证 WASM32 发射器与四端逐位精化说明

> **定位：** 接续 [`l4-verified-wasm-refinement.zh.md`](l4-verified-wasm-refinement.zh.md)，记录 **`GovExec`（全部 21 个 `GovAction` 构造子）的 Lean 4 `#[]` 零公理 WASM32 机器级发射器** 与四端逐位差分核验结果，以及严格不可夸大的 [`B-TCB` / `B-INPUT`](../TCB-ASSUMPTIONS.zh.md) 信任边界。

---

## 一、解决了什么真问题？

在 `daoli-wen-m0` 与 `mirror.sovereign_governance` 中，治理状态机 [`GovExec.lean`](../../formal/Dao/Alignment/Governance/GovExec.lean) 定义了覆盖全部 **21 个 `GovAction` 构造子** 的可执行转移函数 `govStepExec`，此前其可执行机器码仍依赖独立的 Rust/LLVM 编译产物或 Python 解释器，两者之间仅靠有限场景差分测试对齐，缺乏从 `GovStep` / `govStepExec` 到可执行字节码的普适精化定理。

本阶段在严格 **`#[]` 零公理（`Init` + `Dao.Core.*` + `Dao.Alignment.*` ONLY，`core-isolated`，`set_option autoImplicit false`，`set_option genInjectivity false`，零 `Mathlib`、零 `IO`、零 `UInt64`、零 `deriving`、零 `omega`/`simp`、零 `sorry`/`axiom`、零 `native_decide`）** 内，直接复用既有 [`WasmAst`](../../formal/Dao/Alignment/Runtime/WasmAst.lean)、[`WasmSemantics`](../../formal/Dao/Alignment/Runtime/WasmSemantics.lean) 与 [`WasmCodec`](../../formal/Dao/Alignment/Runtime/WasmCodec.lean)，将全部 21 个治理动作编译为 **0 导入、0 浮点、1 页（65,536 字节）** 的 WebAssembly 1.0 二进制模块 `daoli_verified_gov_exec.wasm`。

---

## 二、线性内存 ABI、容量边界与返回值契约

全部结构体与字段均采用 8 字节对齐小端无符号整数布局（`u64` / `i32` 指针，无浮点）：

- **内存与默认指针：** `1` 页 = `65,536` 字节；`GovRuntimeState` 固定槽位 `govStateSize = 8,192` 字节（`1,024` 个 `u64` 字），`GovAction` 固定槽位 `govActionSize = 256` 字节；默认输入状态 `sPtr = 0`、动作 `aPtr = 8,192`、输出状态 `oPtr = 16,384`。
- **12 项显式容量上限（越界必闭锁）：**

| 容量字段 | 上限 | 备注 |
|---|---:|---|
| `max_active_deps` | `16` | `worldFront.activeDeps` |
| `max_lineage` | `64` | `worldFront.lineageAncestry` |
| `max_taints` | `16` | `worldFront.taintSet` |
| `max_cleared` | `32` | `worldFront.clearedTaints` |
| `max_audits` | `32` | `auditDebts` |
| `max_used_aids` | `32` | `usedAttemptIds` |
| `max_contest` | `16` | `openContestations` |
| `max_obls` | `16` | `obligations` |
| `max_deps` | `16` | `depRegistry` |
| `max_receipts` | `16` | `consumedReceipts` |
| `max_pending` | `16` | `pending` |
| `max_inner_deps` | `8` | 动作与条目内部 `deps` / `upstreamDeps` |

- **8 项导出：** `memory`（1 页）、`gov_step_exec_bin`、`validate_inputs`、`dep_valid`、`is_clean_state`、`v5_fence_enabled`、`register_eligible`、`confirm_eligible`（`0` 导入、`0` 浮点）。
- **`gov_step_exec_bin(sPtr, aPtr, oPtr) -> i64` 返回码：**
  - `0`：**失败闭锁（零内存写入）**——任一指针越界、读写缓冲区重叠、非法枚举标签/布尔值、任一列表超容量、或 `u64` 加法溢出；
  - `1`：**转移提交**——将精确编码的新状态写入 `[oPtr, oPtr + 8192)`，并保持该区间外全部内存不变；
  - `2`：**前置守卫拒绝**——`govStepExec s a = none`，内存完全不变。

---

## 三、形式化模块与 `#[]` 零公理定理

1. **[`formal/Dao/Alignment/Runtime/GovExecWasmCore.lean`](../../formal/Dao/Alignment/Runtime/GovExecWasmCore.lean)**（5,766 行）
   - 定义固定 8 字节对齐线性内存谓词 `memHasGovState`、`memHasGovAction` 及对应帧保持引理；
   - 将全部辅助谓词（`copy_words` .. `confirm_eligible`）编译为 WASM 函数，并给出逐项普适精化证明（含 `depFuelMaxDepsEq : depFuelBound maxDeps = 936` 与全部 `exec*Ok` 引理）。
2. **[`formal/Dao/Alignment/Runtime/GovExecWasmModule.lean`](../../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean)**（9,939 行）
   - 实现 `fnValidateInputs`、4 项原地更新器（`fnDropAttemptClean`、`fnSetAttemptStage`、`fnAmendObl`、`fnPrependDep`）、全部 **21 个动作处理器 `wasmAct0..wasmAct20`** 与顶层分发函数 `fnGovStepExecBin`；
   - 汇总导出模块 `verifiedGovExecWasmModule` 与字节流 `verifiedGovExecWasmBytes`，并证明以下 9 项清单锚点（全 `#[]` 零公理）：
     - `verifiedGovExecWasmModule` / `verifiedGovExecWasmBytes`；
     - `verifiedGovExecWasm_zero_imports`（无导入段）；
     - `verifiedGovExecWasm_zero_floats`（字节级零浮点指令扫描为 `true`）；
     - `verifiedGovExecWasm_roundtrip`（`decodeModule (encodeModule ...)` 精确往返）；
     - `verifiedGovExecWasm_overflow_fails_closed`（任一校验失败返回 `0` 且不写内存）；
     - `verifiedGovExecWasm_refines_govStepExec`（对一切合法编码且满足 `govActionNoOverflow s a` 的有界状态与全部 21 个 `GovAction`，`gov_step_exec_bin` 与 `GovExec.govStepExec` 逐位等价，且严格保持 `[0, oPtr)` 与 `[oPtr + 8192, 65536)` 内存不变）；
     - **端到端字节码安全推论**：
       - `verifiedGovExecWasm_clockPumpingImmunity`（拒绝动作保持输出内存 `clock` 与 `seq` 不变；内部提交动作保持 `clock` 且 `seq + 1`；`.clockTick` 推进 `clock + 1` 且保持 `seq`）；
       - `verifiedGovExecWasm_humanSovereigntyBoundary`（当 `suspendedByBrake = true` 时，非人类动作无法在输出内存中将 `suspendedByBrake` 清零；若输出为 `false`，必为 `.humanReauthorize true` 且满足 `isActiveBrake = false ∧ isCleanWorld = true ∧ openContestations = []`）。

---

## 四、离线发射、Manifest 与四端逐位差分结果

- **发射脚本与锁定清单：**
  - [`wen/scripts/emit_verified_gov_exec_wasm.py`](../../wen/scripts/emit_verified_gov_exec_wasm.py) 离线调用 `lean --run` 导出 `verifiedGovExecWasmBytes` 至 `wen/web/dist/daoli_verified_gov_exec.wasm`（遵循 `wen/.gitignore` 中 `web/dist/*` 约定，不强入 git 仓库，由 `--write` 确定性复现），通过 Node `WebAssembly.validate`、零导入、零浮点、1 页内存与 8 项导出核验。
  - [`wen/spec/verified_gov_exec_wasm_manifest.json`](../../wen/spec/verified_gov_exec_wasm_manifest.json) 锁定：
    - 大小：`5,965` 字节；
    - SHA-256：`dd4411ea6e7faee33e1943b2bdca305a1e578c9c84092b4c764ef9c2c4f4a3e2`；
    - `memory_pages = 1`（`65,536` 字节），`exports = 8`，`zero_imports = true`，`zero_floats = true`，`webassembly_validate = true`。
- **四端逐位差分脚本：**
  - [`wen/scripts/verify_verified_gov_exec_wasm.py`](../../wen/scripts/verify_verified_gov_exec_wasm.py) 在 **Lean `GovExec` ≡ Node/V8 `daoli_verified_gov_exec.wasm` ≡ Rust `daoli-wen-m0` ≡ Python `mirror.sovereign_governance`** 之间完成：
    - **`38/38` 场景、`272/272` 步**（覆盖全部 21 个 `GovAction` 构造子）四端逐位一致；
    - **`14/14` 溢出 / 非法标签 / 重叠 / 越界失败闭锁探针** 全部通过。

---

## 五、诚实留界（[`B-TCB` / `B-INPUT`](../TCB-ASSUMPTIONS.zh.md)）

1. **有界 ABI 域限制：** 形式精化定理覆盖的是满足 `memHasGovState`、`memHasGovAction`、`govActionNoOverflow` 与不重叠条件的全部有界状态与全部 21 个构造子；超界输入由 `verifiedGovExecWasm_overflow_fails_closed` 保证以返回码 `0` 闭锁，而非无界动态内存语义。
2. **TCB 外组件：** Node/V8 WebAssembly 执行引擎、操作系统、CPU 硬件、独立由 `rustc`/LLVM 编译的 `daoli-wen-m0` 二进制、Python 运行时以及 Lean 4 内核自身（需另由独立第二内核交叉检查）均不在对象层形式证明之内。
3. **接线与全量门禁：** 本次提交仅包含上述新增独立模块与脚本（不改动 `formal/layers.toml`、`formal/Dao/Alignment.lean`、`formal/Dao/Test/Axioms.lean`、`formal/INDEX.md` 或 `wen/scripts/cutover_verify.py`）；全仓构建、`cutover_verify.py` 与全量测试套按本机最小验证原则未在本机运行，待后续接线与服务器全量检查补齐。
