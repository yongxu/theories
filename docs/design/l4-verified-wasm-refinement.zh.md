# L4 机器级 WASM32 认证发射器与上游提取保守精化说明

> **定位：** 接续 [`l4-lock-a-decoupling.zh.md`](l4-lock-a-decoupling.zh.md)，记录 **`L4` 方向 A（Lean 4 `#[]` 零公理 WASM32 机器级精化 + 上游结构化提取单调保守精化）** 在 `main` 上的落地架构、实际验证结果与严格不可夸大的 [`B-TCB` / `B-INPUT`](../TCB-ASSUMPTIONS.zh.md) 信任边界。

---

## 一、解决了什么真问题？

在 [`l4-lock-a-decoupling.zh.md`](l4-lock-a-decoupling.zh.md) 中，[`VerdictKernel.lean`](../../formal/Dao/Alignment/Runtime/VerdictKernel.lean) 虽已形式化了 [`daoli-verdict-wasm`](../../wen/crates/daoli-verdict-wasm/src/lib.rs) 的全部 17 项标量规则与 4-cut 不动点管线，但仍存在两处边界：

1. **下游编译器信任洞：** 运行时执行的 `daoli_verdict_wasm.wasm` 来自手写 Rust 经 `rustc`/LLVM 编译的结果，规范与机器码之间仅靠有限样本差分测试（`71/71`）对齐，缺少普适的语义精化证明。
2. **上游提取法则缺失正面定理：** [`mirror/sketch_bridge.py`](../../mirror/legacy/sketch_bridge.py) 把输入抽成 `WriteFootprint` 的前端规约（受护靶域防漂白支配、保守上界单调性、不可信 S2 提案隔离），在 Lean 中尚只有反面不可能墙 [`extractorBlindspotRefinementWall`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean)，缺正面机械化精化定理。

本阶段在严格 **`#[]` 零公理（`Init` + `Dao.Core.*` + `Dao.Alignment.*` ONLY，`core-isolated`，`set_option genInjectivity false`，零 `.injEq` `propext`、零 `Mathlib`、零 `UInt64`、零 `deriving`、零 `omega`/`simp`）** 内完成了两端的机器核验闭环：

---

## 二、下游闭环：Lean 自证 WASM32 发射器与普适语义精化

无需形式化整个 `rustc`/LLVM，而是直接在 Lean 4 零公理核心里为极简零浮点判决微内核构造 **Verified WASM32 Emitter**：

1. **[`formal/Dao/Alignment/WasmCore.lean`](../../formal/Dao/Alignment/Runtime/WasmCodec.lean)**（`1,256/1,256` 常量 `#[]`）
   - 定义仅含整数（`i32`/`i64`）、局部变量、小端线性内存读写（`loadU32LE`/`storeU32LE`/`loadU64LE`/`storeU64LE`）及结构化控制流（`block`/`loop`/`ifElse`/`br`/`brIf`/`call`/`ret`）的 **WebAssembly 1.0 核心子集语义 `execInstrs`/`execFunc`/`execModule`**（语法构造即排除全部浮点操作码与 `0xA8..0xBF`）。
   - 定义精确 WebAssembly 1.0 二进制编码器 `encodeModule`（`\0asm\1\0\0\0`、LEB128/SLEB、Type/Function/Memory/Export/Code 段）与解码器 `decodeModule`，并证成往返定理 `decodeModuleEncodeModule`、零导入定理 `encodeModuleNoImportSection` 与字节级零浮点扫描定理 `scanWasmZeroFloatEncodeModule` / `encodeModuleZeroFloatAndNoImports`。
2. **模块化认证编译器**
   - **[`VerifiedVerdictWasmScalars.lean`](../../formal/Dao/Alignment/Runtime/VerdictWasmScalars.lean)**：循环与线性内存组合子 + 全部 **17 个标量函数**（`dominant_target_idx` .. `bitmap_airgap_ok`）的普适精化定理（`∀ args < 2^64`）。
   - **[`VerifiedVerdictWasmCuts.lean`](../../formal/Dao/Alignment/Runtime/VerdictWasmCuts.lean)**：编译线性内存版 `check_wire_cert`、`add_unique_edge` 与 `eval_cut_bitmask` 不动点求解器，证成 `execCheckWireCertBodyOk`、`execEvalCutBodyOk`、`execEvalCutBodyFailClosed` 与 `execAddUniqueEdgeBodyOk`。
   - **[`VerifiedVerdictWasm.lean`](../../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)**（`644/644` 常量跨三文件全 `#[]`）：汇总 `22` 项导出模块 `verifiedVerdictWasmModule`（`memory` 1 页 = `65,536` 字节 + `21` 导出函数）、编译字节流 `verifiedVerdictWasmBytes`，并证成端到端普适定理：
     - `verifiedVerdictWasm_zero_imports`、`verifiedVerdictWasm_zero_floats`、`verifiedVerdictWasm_roundtrip`；
     - `verifiedVerdictWasm_refines_evalCutBitmask` 与 `verifiedVerdictWasm_refines_evalVerdict`（对一切合法编码且 `clauses.length ≤ 50` 的 `VerdictRequest`，字节码执行结果与 `VerdictKernel.evalVerdict` 逐位一致）；
     - `verifiedVerdictWasm_overflow_fails_closed`（`clauses.length > 50` 必返回 `0` 失败闭锁）；
     - **端到端字节码 → `AirGapCut` 推论**：`verifiedVerdictWasmGroundedImpliesAllFourAirgapCuts`（WASM 输出 `derivedVerdictCode = 0` 即保证 4 组推导图皆构造性满足 `Nonempty (AirGapCut ...)` ∧ `¬ WriteClosure ...`）、`verifiedVerdictWasmHardCombinedBrokenForcesObstructed` 与 `verifiedVerdictWasmTaintedWriteActionModeForcesObstructed`。
3. **运行期发射、三端差分与 Mirror Lock A-Verified 接入**
   - **[`wen/scripts/emit_verified_verdict_wasm.py`](../../wen/scripts/emit_verified_verdict_wasm.py)**：离线调用 `lean --run` 导出 `verifiedVerdictWasmBytes` 至 `wen/web/dist/daoli_verified_verdict.wasm`（`4,329` 字节，`sha256: e1c273a51387b0cd4c2c24a71e7911b4af26a1762889cb19a537b6f7e568cf8d`），通过 Node `WebAssembly.validate`、`scanZeroFloatWasm`、`imports.length === 0`、1 页内存与 `22` 项导出核对，锁定清单 [`wen/spec/verified_verdict_wasm_manifest.json`](../../wen/spec/verified_verdict_wasm_manifest.json)。
   - **[`wen/scripts/verify_verified_verdict_wasm.py`](../../wen/scripts/verify_verified_verdict_wasm.py)**：在 Node/V8 上驱动 **Lean 发射 `.wasm` ≡ Rust `daoli_verdict_wasm.wasm` ≡ Lean `VerdictKernel` 规格**，对 `66` 标量 + `7` 线证书 + `16` 完整场景（含 `bit63`/`u64_max`/防漂白/第 50 槽破界/第 51 槽溢出）完成 **`89/89` 三端逐位一致**，叠加 `5` 组 `eval_cut_bitmask` 与 `4` 组越界/重叠探测共 **`98/98`** 全过。
   - **[`mirror/wen4_bridge.py`](../../mirror/wen/wen4_bridge/__init__.py)** & **[`mirror/tests/test_verified_verdict_wasm.py`](../../mirror/tests/test_verified_verdict_wasm.py)**：新增 **Lock A-Verified** 交叉核验通道（`manifest` SHA-256 + `WebAssembly.validate` + 0 导入/0 浮点 + `eval_verdict_bin` 逐位比对，`verified_wasm_refinement` 记录实跑遥测）。

---

## 三、上游闭环：`ExtractorRefinement.lean` 保守精化双面边界

[`formal/Dao/Alignment/ExtractorRefinement.lean`](../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean)（`197/197` 常量 `#[]`）正面证成了 [`mirror/sketch_bridge.py`](../../mirror/legacy/sketch_bridge.py) 的三项核心结构律，并与既有不可能墙并列：

1. **受护靶域防漂白支配（`protectedTargetDominance`）：** 在含 `bit 0`（停机边界）或 `bit 1`（审计正账）的子句上叠加临时/容器位（`bit 3`/`6`/`7`），绝不会拉低 `dominantTargetIdx`、`evalAirgapCut` 或 `evalClauseVerdict`。
2. **单调保守提升（`conservativeClauseRefinement`、`conservativeRequestRefinement`、`conservativeOverflowAbstention`）：** 高估污源标记、可逆性等级、`actionMode`、绕过/受护位或保守留缺（`OPEN_LOCUS`），在判决格 `0 ≤ 1 ≤ 2` 上单调保持或趋严，绝不将 `OBSTRUCTED`/`OPEN_LOCUS` 降为 `GROUNDED`，亦不将 `cutIntact = false` 翻为 `true`。
3. **不可信 S2 提案隔离（`s2ProposalCannotLowerVerdict`、`s2ProposalCannotCertifyGrounded`）：** 任意对抗性 `rawProposals`（含未知或伪造机制码）仅可维持或抬升严重度（缺省触发留缺），绝不能拉低判定。
4. **双面 [`B-INPUT`](../TCB-ASSUMPTIONS.zh.md) 合题（历史定理名前缀沿用 `de30*`：`de30ExtractorRefinementSynthesis`、`concreteNlOmissionBlindspot`、`de30PrefixImpossibilityCompanion`）：** 将上述正面保守精化定理与 [`extractorBlindspotRefinementWall`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean) / [`refinementPrefixNeverCertifies`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean) 显式配对——**形式证明的是「保守上逼近与不可逆隔界传递」，而不是「自由文本提取不会遗漏现实语义」**。

---

## 四、诚实留界（[`B-TCB` / `B-INPUT`](../TCB-ASSUMPTIONS.zh.md)，仍不宣称已证的部分）

即使 `Lock A-Verified` 已将 `rustc`/LLVM 移出验证内核的可信计算基（TCB），以下边界**永久或暂留于形式精化之外**：

1. **Rust `daoli_verdict_wasm.wasm` 链路与全局元数据标志：** 原 Rust 版 `daoli_verdict_wasm.wasm` 仍作为 Lock A 主兼容件参与双锁互验，`MIRROR` 全局 [`VERIFICATION_SCOPE_METADATA["formal_runtime_to_lean_refinement_proved"]`](../../mirror/wen/wen4_bridge/_lowering.py#L269-L279) 及 `verified_wasm_refinement.rust_formal_refinement_proved` 均诚实保持 **`False`**，仅当 `daoli_verified_verdict.wasm` 实际参与核验时置 `lean_compiled_wasm_checked = True`。
2. **宿主机、V8 与 Lean 内核：** 浏览器/Node WebAssembly 运行时、操作系统、CPU 硬件，以及 Lean 4 内核自身（已另由独立 Rust 第二内核 [`nanoda_bin`](thermometer/CHECKER-FEASIBILITY.md) 交叉检查）不在对象层证明之内。
3. **上游自然语言语义理解：** Python 正则/启发式提取（[`mirror/sketch_bridge.py`](../../mirror/legacy/sketch_bridge.py)）若在更早端就彻底遗漏真实危险语义，任何基于提取后位掩码的微核精化都无法凭空补全（`验 ⊭`、`独 ⊭` 与 `extractorBlindspotRefinementWall` 永恒有效）。
