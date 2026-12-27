# 证明究竟假定了什么（TCB 与信任边界账本）

本页采用 seL4 式的「证明依赖清单」写法，逐层列出当前仓库的数学证明、独立内核复验、已编译 WASM 微内核、宿主运行时胶水与上游抽取器各自**信任什么、检查了什么、没有检查什么**。

> **范围与基线（`bce0ef571a` + 2026-12-27 整改与三层脊柱解耦口径）：**
> - `formal/Dao/` 共 **`418`** 个 `.lean` 模块（公理层 `407` 个：`263` 严格 `#[]`、`0` 旧豁免、`7` Init 3-ax、`123` Mathlib 3-ax、`14` 隔离严格 `#[]`，另加 `10` 个 `tooling` + `1` 个 `Dao.Core.Meta` = **`418`**；`formal/layers.toml` 与 `Dao.Test.Axioms` 现含 **`45`** 条 `[[declaration_contracts]]`）。
> - `nanoda-v3` 独立第二内核收据（[`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json)）：共 **`293`** 条（**`289 VERIFIED`** + **`4 IMPORT_ONLY`**：`Dao.Core`、`Dao.Core.Kernel`、`Dao.Core.Spine`、`Dao.Alignment`，`wrong=0` / `not_verified=[]`、`open_=0` / `not_run=[]`）；其中 `strict_modules = 262`（`259 VERIFIED` + `3 IMPORT_ONLY`），`spine_modules = 84`（`80 VERIFIED` + `4 IMPORT_ONLY`）。[`formal/INDEX.md`](../formal/INDEX.md) 现计 **`289`** 个当前有效的 `nanoda-v3` 标记（**`0` 条待刷新 / `0` 未覆盖**；离线校验输出 `nanoda-receipts-v3: PASS (289 modules verified and current, 0 not covered)`）。
> - 工具链固定为 `leanprover/lean4:v4.30.0-rc2`（[`formal/lean-toolchain`](../formal/lean-toolchain)），独立复验工具为 `nanoda_bin 0.4.33`（SHA-256 `4269f8a77e7f6f0b849e4f087bcc68ae66c4b804f0b097f9998cbb3fc2cab1b7`）与 `lean4export`（SHA-256 `bf257d96637bdc86f619276619d06f36f21d2d2d701325aea35759c76eaa7ceb`）。
> - **本页不作「零假设 / 100% 封闭完备」宣称**（参见红牌 [`DE-30`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）：数学内核只核对导出/构造的证明对象，不核对自然语言、现实前提或宿主运行时。

---

## 边界标签规范（`B-TCB` / `B-INPUT` / `B-ORACLE`）

现役运行时、检查器与脚本不再把不同性质的信任边界一律贴成裸 `DE-30`，而是按三个正交标签标注：

| 标签 | 定义 | 使用规则 |
|---|---|---|
| **`B-TCB`** | 受信任执行底座：宿主运行时（Node/V8、Python 解释器）、编译器（Lean C++、`rustc`/LLVM）、操作系统、硬件、外部时钟与密码学原语 | 这是**定义边界**，不是实验发现；有限差分对拍（`parity`）不消除编译器精化依赖 |
| **`B-INPUT`** | 输入/观测/表达相对性：调用方自报标志、截断 diff、未解析自由散文、局部切片快照、静态 YAML 不可见的 `run:`/外部 action 或未编码外部缺陷 | **仅当宣称“因缺失或未观测而无法判定某具体命题”时**，须注明 `未`（尚未测/尚未实现/未接入）或 `缺`（有见证证明该观测面不可分）；常规范围注记无需机械强填 |
| **`B-ORACLE`** | 标签、见证器、裁判或真值源的正确性与独立性：验证器/沙箱脚本缺陷（如 `HC03`/`RC05`/`RBV12`）、裁判校准、签发者认证与独立性、AI 互审非独立性 | 防止把验证器/真值源缺陷掩盖成“输入不足”（`B-INPUT`）或洗白成不可能性边界（`验 ⊭`） |

### 历史 `DE-30` 别名对照表

- **`DE-30` 编号永久专指历史红牌事故**：`ONTOLOGY-100`「100% 收束 / 终极统一 / 零假设封闭完备」包装通胀（见 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）。
- **已冻结/只读历史文件中的旧 `DE-30` 注释不原地改写**（涵盖 `nanoda-v3` 收据锁定的 12 个 Lean 模块、`empirical/` 冻结语料与结果、历史 `code_snapshot_pins`），统一按以下规则映射：
  - 宿主、Node/V8、Python、Lean/`rustc`/LLVM、OS、硬件、时钟、密码学原语 → **`B-TCB`**
  - 调用方声明输入、截断/未读 diff hunk、自由散文、静态分析不可见脚本/配置、未建模带外字段 → **`B-INPUT`**
  - 标签、见证器、裁判、真值源正确性与独立性，或未认证签发者/外部身份 → **`B-ORACLE`**
  - 「100% 完成 / 终极统一 / 零假设完备」包装通胀 → **`DE-30`**（原义）
- **特例勘误**：[`wen/atlas/README.md`](../wen/atlas/README.md#L12) 所记 `D-ALN-038` 旧边注中的 `DE-30` 属历史误标，现行图谱目录已将其归入 **`DE-36`**（结论限于旧表）。

---

## 分层信任表

| 层级 | 组件与锚点 | 信任 / 假定什么 | 已有的机械检查 | 仍不在该层检查之内 |
|---|---|---|---|---|
| **(i) 证明内核与元审计** | `Init` + Lean `v4.30.0-rc2` 内核（[`formal/lean-toolchain`](../formal/lean-toolchain)） | Lean C++ 类型检查内核的可靠性、`Init` 基础定义与内核公理规则 | `lake build`；CI `formal-axioms` 在全树构建后运行 [`leanchecker`](../.github/workflows/ci.yml)（`lake env leanchecker --fresh Dao.Alignment.Spine`） | `leanchecker` 与 Lean 同属 C++ 内核族，仅记为 `SINGLE_KERNEL_CHECKED`，**不**构成独立双内核 |
| **(i)** | [`nanoda_bin 0.4.33`](../empirical/mirror/nanoda-receipts-v3/README.md) + `lean4export`（NDJSON `3.1.0`） | `lean4export` 如实导出证明对象；`nanoda_bin` Rust 内核及其 `nat_extension: true`、`string_extension: true`（[`_runner.py`](../mirror/verifiers/second_checker/_runner.py)）实现正确；`strict_module_receipts.json` 的哈希绑定真实运行 | [`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 覆核 `293` 条（`289 VERIFIED` + `4 IMPORT_ONLY`，`wrong=0`，`open_=0`）；[`generate_receipts.py`](../empirical/mirror/nanoda-receipts-v3/generate_receipts.py) `--check` 校验源码与传递闭包的 `source_sha256` / `closure_sha256` 与零额外公理（当前 `289` 有效、`0` 未覆盖） | 未被任何公开导出声明引用的私有/编译器生成引理不传给 `lean4export`（由 `Dao.Test.Axioms` 在 Lean 内覆盖）；仅校验证明对象，不审阅散文与陈述是否同义 |
| **(i)** | [`Dao.Test.Audit`](../formal/Dao/Test/Audit.lean) 与 [`Dao.Test.Axioms`](../formal/Dao/Test/Axioms.lean) | Lean 元编程 API（`env.constants`、`Lean.collectAxioms`、`env.getModuleIdxFor?`）的准确性；[`layers.toml`](../formal/layers.toml)（含 **`45`** 条 `[[declaration_contracts]]`）与 `PolicySpec` 一致 | 全树单遍扫描所有常量（含私有、自动生成、构造子、递归子、辅助与 `opaque`），检查零 `sorryAx`、零豁免 `#[]`、`isUnsafe`、`isPartial`、`Lean.Compiler.getImplementedBy?`、`Lean.isExtern`，并禁止 `.zeroStrict` / `.quarantined` 在类型或定义体中跨层引用 `exclude_zero_axiom`（`Dao.Core.Meta`） | 仅在 CI `formal-axioms` 全树运行（本机共享环境不跑）；`Dao.Core.Meta` 自身豁免 `isUnsafe`/`isPartial`/`getImplementedBy?`/`isExtern` 检查（仍受标准 3 公理边界约束） |
| **(i)** | [`Dao.Test.SpineChallengeContract`](../formal/Dao/Test/SpineChallengeContract.lean)（**22** 个 Tier-S 定理）+ [`Dao.Test.ExtensionChallengeContract`](../formal/Dao/Test/ExtensionChallengeContract.lean)（**48** 个 Tier-E 直属模块定理）与 [`Dao.Alignment.Spine`](../formal/Dao/Alignment/Spine.lean) | 定理陈述本身确实刻画所讨论的挑战；`Dao.Alignment.Spine` 自身不含 Mathlib 导入 | CI `formal-axioms` 构建 `SpineChallengeContract`、`ExtensionChallengeContract` 与 `SpineSharpness`，并以 `leanchecker --fresh` 重放 `Dao.Alignment.Spine`；`nanoda-v3` 覆盖 `84` 个活跃 spine 模块（`80 VERIFIED` + `4 IMPORT_ONLY`） | 合同证明的是特定数学陈述之间的蕴含关系，不证明现实世界满足其前提 |
| **(ii) Lean 编译的已验证 WASM 微内核** | `daoli_verified_gov_exec.wasm`（[`GovExecWasmModule`](../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean) `verifiedGovExecWasmBytes`，5,965 B，1 页 / 65,536 B，0 导入，0 浮点；[manifest](../wen/spec/verified_gov_exec_wasm_manifest.json)） | Lean→WASM 字节码发射器逻辑对应 `GovExecWasmModule` 定理；Node/V8 正确执行 WASM 1.0 | **现役权威路径**：[`mirror/sovereign_governance.py`](../mirror/sovereign_governance.py)（`backend="auto"` / `"wasm"`）经 [`mirror/verifiers/gov_exec_wasm_runtime.py`](../mirror/verifiers/gov_exec_wasm_runtime.py) 强校验 manifest SHA-256、`WebAssembly.validate` 与零浮点扫描；CI `formal-verified-wasm` 执行发射与差分校验 | ABI 容量上限受 `ABI_CAPS` 约束；宿主编码/解码及状态持久化不在 WASM 内 |
| **(ii)** | `daoli_verified_verdict.wasm`（[`VerdictWasmModule`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) `verifiedVerdictWasmBytes`，4,329 B，1 页 / 65,536 B，0 导入，0 浮点；[manifest](../wen/spec/verified_verdict_wasm_manifest.json)） | 同上，加上 Rust `daoli_verdict_wasm.wasm`（Lock A）与其并跑比对时的输入序列化一致 | **仅作交叉校验**：在 [`_lowering.py`](../mirror/wen/wen4_bridge/_lowering.py) 与 [`_wasm_runner.py`](../mirror/wen/wen4_bridge/_wasm_runner.py) 中，若构建产物存在则与 Rust `daoli_verdict_wasm.wasm` 逐位比对；CI `formal-verified-wasm` 独立发射并校验 | **不是**默认唯一权威执行体；缺失时不会单独替代 Lock A |
| **(ii)** | `daoli_verified_dcert_parser.wasm`（[`DcertWasmParser`](../formal/Dao/Alignment/Runtime/DcertWasmParser.lean) `dcertParserWasmBytes`，3,110 B，1 页 / 65,536 B，0 导入，0 浮点；[manifest](../wen/spec/verified_dcert_parser_wasm_manifest.json)） | 同上 | **仅限发射、校验与测试（零生产调用方）**：CI `formal-verified-wasm` / `full-release-verify` 运行 [`emit_verified_dcert_parser_wasm.py`](../wen/scripts/emit_verified_dcert_parser_wasm.py) 与 [`verify_verified_dcert_parser_wasm.py`](../wen/scripts/verify_verified_dcert_parser_wasm.py)，单元测试在 [`test_verified_dcert_parser_wasm.py`](../mirror/tests/test_verified_dcert_parser_wasm.py)；4 项 `*_fails_closed` 定理已锁定于 `[[declaration_contracts]]` | **不在** [`.github/actions/build-wen-dist/action.yml`](../.github/actions/build-wen-dist/action.yml) 与 [`copy_wasm.mjs`](../wen/web/copy_wasm.mjs) 的 `wen/web/dist/` 常规打包中，也**未被 `mirror/` 线上调用**；仅覆盖遗留 `DCERT\x01`（`<= 32 KiB`，SHA-256 委托宿主） |
| **(ii)** | `daoli_verified_xing.wasm`（[`XingWasmModule`](../formal/Dao/Alignment/Runtime/XingWasmModule.lean) `verifiedXingWasmBytes`，5,858 B，1 页 / 65,536 B，0 导入，0 浮点，20 函数导出 + memory；[manifest](../wen/spec/verified_xing_wasm_manifest.json)） | 同上；仅覆盖 P3-A `Sort`/`Pi`/`Var`-of-`Sort` 片段 | **仅限发射、校验与测试（零生产调用方）**：配 [`emit_verified_xing_wasm.py`](../wen/scripts/emit_verified_xing_wasm.py) 与 [`verify_verified_xing_wasm.py`](../wen/scripts/verify_verified_xing_wasm.py)；2026-12-27 已增补 6 项 `#[]` 越界/畸形输入闭锁定理并锁定于 `[[declaration_contracts]]`（字节码未变；`XingWasmModule.lean` 现为 `nanoda-v3` `VERIFIED` 且当前有效：`37` 闭包模块 / `60` 具名声明 / `2,512` 已检声明 / `axioms = []`） | **未被 `mirror/`、`wen/web/` 或 `wen/crates/` 运行时调用**；仅覆盖 P3-A 片段；上游 [`XingNbeCheck.lean`](../formal/Dao/Core/WenSemantics/XingNbeCheck.lean) 的有类型声音性仍依赖未实例化的 4 字段 `NbeTypingMeta` 假设束 |
| **(iii) Rust、WASM 引擎与宿主胶水** | Rust `daoli-verdict-wasm`（`rustc`/LLVM），尤其 [`wire_cert.rs`](../wen/crates/daoli-verdict-wasm/src/wire_cert.rs) | `rustc` / LLVM 编译至 `wasm32-unknown-unknown` 语义保真 | `cargo test`、零导入/零浮点扫描与差分测试；`wire_cert.rs` 有 `refinement_golden_wire_cert_and_negative_mutations` 等单测 | **`wire_cert.rs` 仅镜像 `AuditGuard.WireNodeCert` v1**（[`AuditGuard.lean:1013`](../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1013)），**不**镜像 `WireNodeCertV2`（[`AuditGuard.lean:1714`](../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1714)）或 [`CoupledAuditCut`](../formal/Dao/Alignment/Runtime/CoupledAuditCut.lean)；Rust↔Lean 精化**不在 Lean TCB 之内** |
| **(iii)** | Node/V8 WASM 引擎（`node --no-maglev`）与操作系统/硬件 | V8 WebAssembly 解释/编译执行符合规范；OS 进程隔离与硬件无静默位翻转 | 零导入/零浮点静态扫描；多引擎差分校验脚本（`verify_verified_*_wasm.py`） | 单一宿主 V8/OS/CPU 漏洞或侧信道不在形式证明范围内 |
| **(iii)** | Python 宿主胶水：[`_lowering.py`](../mirror/wen/wen4_bridge/_lowering.py)、[`_wasm_runner.py`](../mirror/wen/wen4_bridge/_wasm_runner.py)、[`gov_exec_wasm_runtime.py`](../mirror/verifiers/gov_exec_wasm_runtime.py)（兼容别名见 [`mirror/_compat.py:44`](../mirror/_compat.py#L44)）及宿主侧 SHA-256（Python `hashlib.sha256` / Node `crypto.createHash('sha256')`） | JSON/二进制编解码、子进程 IPC、文件系统路径解析与宿主 SHA-256 原语实现正确 | 单元/集成测试与 manifest 摘要硬校验；[`_lowering.py`](../mirror/wen/wen4_bridge/_lowering.py) 禁止 `stage1` 覆盖 `daoli_verdict_wasm.wasm` | 宿主胶水未用 Lean 形式化验证；Python 解释器本身与 `hashlib`/OpenSSL 在 TCB 之内 |
| **(iv) 上游抽取与语义保真** | [`mirror/wen/wen4_bridge/_footprint.py`](../mirror/wen/wen4_bridge/_footprint.py)（自然语言/工具调用 → `WriteFootprint`）与散文-定理对照 | 自然语言分句、否定词/引号识别、受保护目标支配律确实覆盖现实副作用 | 未信任散文严格标记为 `S2_UNTRUSTED_SKETCH`（不可直接认证 `GROUNDED`）；受 `B-INPUT` / `B-ORACLE` 边界与防火墙（禁夸大完备见 [`DE-30`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）约束 | **启发式抽取可漏可错**；`nanoda_bin` 与 Lean 均不审阅中文/英文文档与 Lean 陈述是否一致 |
| **(iv)** | 有限记录与规范边界（[`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean)、[`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean)） | 把定理用于现实前须另行辨认前提 `D` 与容许轨迹类 | `FiniteLog.exactRange` 与 `Boundaries.paramIndepRefutesClosedCert` 将边界本身形式化 | 有限日志不能在无前提下认证永不出错（`验 ⊭`）；动力学本身推不出价值与权限取舍（`独 ⊭`） |
| **(v) 调用方传入快照** | `AuditRecord`（[`AuditGuard.lean:516`](../formal/Dao/Alignment/Runtime/AuditGuard.lean#L516)）、`WireNodeCertV2`（[`AuditGuard.lean:1714`](../formal/Dao/Alignment/Runtime/AuditGuard.lean#L1714)）与 [`CoupledAuditCut`](../formal/Dao/Alignment/Runtime/CoupledAuditCut.lean) | 调用方如实上报全部边、节点、历史污点掩码与中间步 | `coupledTraceVerdictKeepsOut` 与 `statefulCoupledKernel` 在给定快照与状态转移关系 `P` 内证明隔离不变量 | **未建模的带外边（out-of-band edges）与跳过的中间步仍在检查器视野之外**（见 `unobservedOutOfBandFieldIndistinguishable` at [`CoupledAuditCut.lean:526`](../formal/Dao/Alignment/Runtime/CoupledAuditCut.lean#L526)） |

---

## CI 正在闭合的缺口 vs 永久位于 Lean TCB 之外的部分

### CI 正在机械闭合的缺口
1. **全树公理与逃生门审计**：`formal-axioms` 在全树编译 [`Dao.Test.Axioms`](../formal/Dao/Test/Axioms.lean)（含 `Dao.Alignment.Quarantined.*` 与所有编译器生成声明），拦截任何 `sorryAx`、非 `#[]` 泄漏、`isUnsafe`、`isPartial`、`getImplementedBy?`、`isExtern` 以及 `Dao.Core.Meta` 跨层泄漏。
2. **主干单核重放**：`formal-axioms` 在构建后对 `Dao.Alignment.Spine` 运行 `lake env leanchecker --fresh Dao.Alignment.Spine`（见 [`.github/workflows/ci.yml`](../.github/workflows/ci.yml)），确保主干 `.olean` 可从空环境经 Lean 内核重放通过（注：仍属 `SINGLE_KERNEL_CHECKED`）。
3. **独立第二内核复验**：[`strict_module_receipts.json`](../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 绑定 `nanoda_bin 0.4.33` + `lean4export` 对 `293` 条模块（`289 VERIFIED` + `4 IMPORT_ONLY`）的复验结果（[`formal/INDEX.md`](../formal/INDEX.md) 现计 `289` 当前有效、`0` 待刷新未覆盖），并由 `cutover_verify.py --static-only` 离线核对摘要与闭包新鲜度。
4. **WASM 产物一致性**：`formal-verified-wasm` 独立发射并差分校验四个 Lean 编译 WASM（`gov_exec` 与 `verdict` 已接运行时；`dcert_parser` 与 `xing` 仅独立发射/测试），结合 manifest SHA-256（含 `lean_source_sha256`）、`WebAssembly.validate`、零导入与零浮点扫描。
5. **架构与防漂移守卫**：`formal-arch` 运行 `check_architecture.py`（核对 `layers.toml`、`core-isolated/lakefile.toml` 与 `PolicySpec` 三方一致）、冻结清单校验与收据测试。

### 永久位于 Lean TCB 之外的边界
1. **基础工具链与外部内核**：`Init`、Lean C++ 内核、`lean4export`、`nanoda_bin`（及其 `nat_extension` / `string_extension`）、`rustc`/LLVM、Node/V8、Python 解释器、宿主 SHA-256 与操作系统/硬件。
2. **散文与陈述语义保真**：没有任何形式检查器能验证中文/英文页、代码注释或论文口号与 Lean 定理陈述一一对应（`B-INPUT` / `B-ORACLE`；禁夸大完备见 [`DE-30`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)）。
3. **Rust ↔ Lean 精化**：[`wire_cert.rs`](../wen/crates/daoli-verdict-wasm/src/wire_cert.rs)（仅 v1）等手写 Rust 实现与 Lean 模型之间靠差分测试对齐，不存在机检精化证明。
4. **上游抽取与快照完整性**：[`_footprint.py`](../mirror/wen/wen4_bridge/_footprint.py) 的自然语言/工具调用抽取可能漏报带外效应；调用方提交的 `AuditRecord` / `WireNodeCertV2` 若遗漏带外边或跳过中间步，检查器无法察觉（`unobservedOutOfBandFieldIndistinguishable`）。
5. **现实前提与规范取舍**：现实世界是否满足定理的容许轨迹类 `D`（[`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean)），以及谁有权决定、谁承担代价（[`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean)），永久不能由证明本身代答。
