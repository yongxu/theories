# P3 设计说明：`Xing` 核校验内核的零公理 Lean-to-WASM 形式化编译（P3-A）

> **已归档（2026-12-27）：** 本设计对应的 8 个零公理 Lean 模块与发射/验证脚本、清单因零生产调用方已完整移入 [`history/verified-wasm-experimental-20261227/`](../../history/verified-wasm-experimental-20261227/README.md)（抢救引用 `refs/salvage/verified-wasm-experimental-20261227`）。本页保留为历史设计记录。
> **原状态**：P3-A 已完成并经本地聚焦编译、单遍零公理审计、字节码发射校验与三方差分对拍。  
> **授权依据**：Ren 于 2026-12-26 明确授权推进 P3。  
> **基线模式**：沿用已落地的 [`VerdictWasmModule.lean`](../../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) 与 [`GovExecWasmModule.lean`](../../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean) 的纯 `Init` 零公理（`#[]`）Lean-to-WASM 编译与 `WasmSemantics` / `WasmCodec` 端到端字节码可靠性路线。

---

## 1. 目标、范围与 P3-A / P3-B 边界

### 1.1 P3-A 已形式化编译并证毕的子集

`verifiedXingWasmModule`（`verifiedXingWasmBytes`）在严格零公理（`#[]`，纯 `Init`，零 Mathlib、零 `sorry`、零 `axiom`、零 `native_decide`、零 `unsafe`、零 `omega`/`simp`）下，将 `daoli-wen-li`（`Xing`）核心校验内核的 **4 个决定性分层**编译为单个 **32 函数（20 导出函数 + 1 导出线性内存）**、**0 导入**、**0 浮点指令**、**1 页（`65536` 字节）**的 WebAssembly 1.0 二进制模块（**`5858` 字节**，SHA-256 `bc973ef86dd18a0389d73529760b6747ed69234d1cc5a2a27d0dc8af9a3d7e0c`）：

| 层 | 导出函数（共 20 个） | 内部函数编号 (`fnIdx`) | 语义规范与已证可靠性定理 |
|---|---|---|---|
| **第 1 层：四位认识论墙格与准入门** | `wall_valid`, `wall_join`, `wall_le`, `wall_is_pure_li`, `wall_contains`, `wall_allows_fix`, `wall_item_admit_ok` | `0..6` | 完整编译 `WallMask`（`言=1`、`效=2`、`果=4`、`运=8`）与 `law.rs` 条目准入律（`PositedUnderLi` / `FixOutsideYun` / `FixInHiddenLv`）；全部 7 个函数在任意 `u64` 输入上逐比特精化 `XingUnifiedMeta` 与 `wallItemAdmitSpec` |
| **第 2 层：宇宙层级 DAG 代数与精确判定** | `validate_level_dag`, `level_eval`, `level_can_be_zero`, `level_leq_dec`, `level_eq_dec`, `level_is_always_zero` | `7, 8, 9, 20, 21, 23`（内部辅助 `10..19, 22`） | 拓扑 `LevelNode` DAG（`≤ 128` 节点、`≤ 16` 参数、`≤ 12` `imax`-RHS 分裂参数）的 `FlatNorm` 符号范式分支判定；返回值 `2` 直接推出语义 `levelLeq` / `LevelEq` / `levelIsAlwaysZero`（对**全部**参数赋值 `val : Nat → Nat` 成立），`level_eval` 含 `u64Max` 溢出 fail-closed（返回 `0`） |
| **第 3 层：`DTm` 结构、墙污染、闭项与预扫门** | `validate_tm_dag`, `tm_wall_of`, `tm_wall_ok`, `tm_is_closed`, `tm_prescan_item` | `24..28` | 全 11 构造子 `DTm` 扁平 DAG（32 B/节点，`≤ 128` 节点，`≤ 128` 签名条目）；`tm_wall_of`/`tm_wall_ok` 精化 `XingDesc.wallOfTm` 并对前向常量引用 fail-closed；`tm_is_closed` 经 O(N) `tmMinBound` 充要桥精化 `XingDesc.isClosedAt`（含 `Var u64Max` 溢出 fail-closed）；`tm_prescan_item` 合并墙单调、闭项、前向引用与 `law.rs` 准入门 |
| **第 4 层：声明式 `DHasType` 类型校验子集** | `xing_check_prop_type`, `xing_check_sort_eq` | `30, 31`（内部递归 `29 = sort_of_core`） | 覆盖 `Sort l`、`Pi A B`、`Sort` 绑定变元 `Var k` 与语义宇宙转换（`dHasTypeSortConv`），完整支持非直谓 `Prop`（`imax u 0 = 0`）与宇宙多态类型；当返回 `2` 时，**直接由解编码后的 WASM 字节码推出 `XingDescTyping.DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort ...)`**（对任意 `env, sig, w` 成立） |

### 1.2 P3-B 留待后续推进的范围（诚实划界）

本阶段（P3-A）**不**宣称已将完整 `daoli-wen-li` 类型检查器全部编译到 WASM。以下部分明确留在 P3-B，未在本模块中实现，遇到对应节点时 `xing_check_prop_type` / `xing_check_sort_eq` 一律 **fail-closed 返回 `0`**：

- 完整 $\beta / \zeta / \delta / \iota$ 弱头正规化（WHNF / NbE）与函数 $\eta$-转换；
- 通用双向类型推导与校验（`Lam`、`App`、`Let`、`Fix`、宇宙多态 `Const` 实例化与透明展开）；
- 归纳类型（`Ind` / `Ctor` / `Rec`）严格正性检查、递归子类型合成与 `Prop` 大消去检查；
- 超出固定静态界限的输入：`> 128` 层级/项 DAG 节点、`> 16` 宇宙参数、`> 12` `imax`-RHS 分裂参数、`> 128` 签名条目、`> 32` 嵌套 `Pi` 深度、`u64Max` 溢出。以上全部在 WASM 与 Lean 规约中显式 fail-closed（返回 `0`）。

---

## 2. 模块拆分与代码结构（8 个纯 `Init` 零公理模块）

为保持增量编译速度与清晰分层（避免单文件超过数千行导致 Lean 编译退化），全部代码按依赖链拆分为 8 个模块，全部位于 `formal/Dao/Alignment/Runtime/`：

| 模块 | 行数 | 职责与核心定理 |
|---|---:|---|
| [`XingWasmCore.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingWasmCore.lean) | 2540 | 1 页线性内存 ABI 常量、通用指令步进引理、4-bit 墙格 7 函数（`fnIdx 0..6`）精化、`LevelNode`/`FlatNorm` 语义模型与 `levelLeqDagSound` / `levelEqDagSound` / `levelIsAlwaysZeroDagSound` |
| [`XingLevelWasm.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingLevelWasm.lean) | 2837 | 内存谓词（`memHasLevelDag`/`memHasFlatNorm` 等）、帧不变引理、`fnValidateLevelDag` (`7`)、`fnNormZero`..`fnNormLeq` (`10..14`)、`fnComputeImaxRhs` (`16` 代码)、`fnExtractSplitBits` (`17`)、`fnBuildPosMask` (`18`) |
| [`XingLevelDecWasm.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingLevelDecWasm.lean) | 1736 | `execComputeImaxRhsBody` (`16`) 与分支符号范式求值器 `fnEvalBranchDag` (`15`, `execEvalBranchDagBody`) |
| [`XingLevelApiWasm.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingLevelApiWasm.lean) | 3009 | 顶层宇宙层级 API：`fnLevelEval` (`8`)、`fnLevelCanBeZero` (`9`)、`fnLevelLeqCore` (`19`)、`fnLevelLeqDec` (`20`)、`fnLevelEqDec` (`21`)、`fnLevelIsAlwaysZeroCore` (`22`)、`fnLevelIsAlwaysZero` (`23`) |
| [`XingTmWasm.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingTmWasm.lean) | 1083 | 32 字节 `TmNode` 布局（全 11 `DTm` 构造子）、`decodeTm`、`tmMinBound` 与 `isClosedAtIffMinBound`、`tmHasFix`、`tmConstsLt`、`fnValidateTmDag` (`24`, `execValidateTmDagBodyOk`) |
| [`XingTmGateWasm.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingTmGateWasm.lean) | 2734 | 项墙与预扫门：`fnTmWallOf` (`25`)、`fnTmWallOk` (`26`)、`fnTmIsClosed` (`27`)、`fnTmPrescanItem` (`28`, `execTmPrescanItemBody`) |
| [`XingTypeWasm.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingTypeWasm.lean) | 2562 | `dHasTypeSortConv`、`sortOfDag` / `sortOfDagSound`、`fnSortOfCore` (`29`)、`fnXingCheckPropType` (`30`)、`fnXingCheckSortEq` (`31`)、`xingCheckPropSpecSound`、`xingCheckSortEqSpecSound` |
| [`XingWasmModule.lean`](../../history/verified-wasm-experimental-20261227/formal/Dao/Alignment/Runtime/XingWasmModule.lean) | 1609 | 组装 32 函数 / 21 导出模块 `verifiedXingWasmModule` / `verifiedXingWasmBytes`、编解码不变式、全部 20 导出 `execModule` 精化及端到端定理 `verifiedXingWasm_bytecode_endToEnd_sound` |

配套脚本（已随模块归档，均仅使用 Python 3 标准库、兼容 `python3 -B -O`、零浮点、零裸 `assert`、零宿主机路径泄漏）：
- 发射与校验器：[`emit_verified_xing_wasm.py`](../../history/verified-wasm-experimental-20261227/wen/scripts/emit_verified_xing_wasm.py)
- 三方差分验证器：[`verify_verified_xing_wasm.py`](../../history/verified-wasm-experimental-20261227/wen/scripts/verify_verified_xing_wasm.py)

---

## 3. 1 页（64 KiB）线性内存 ABI 与数据结构布局

模块仅声明 1 页（`65536` 字节）线性内存（导出名 `"memory"`），无动态分配，调用方与内部工作区严格隔离：

| 地址区间（字节） | 大小（字节） | 用途 | 写权限与隔离保证 |
|---|---:|---|---|
| `[0, 32768)` | 32768 | 调用方输入/输出缓冲（`LevelNode[]`、`TmNode[]`、`env[16]`、`sigWalls[]`、输出槽 `outPtr`） | 仅显式传入的 `outPtr`（8 字节）可写；所有其他调用方字节均已证帧保持（`memPreservesRange`） |
| `[32768, 51200)` | 18432 | `scratchNorm`：`128 × 144` B `FlatNorm` 数组（`c:u64, pmask:u64, k[16]:u64`） | 内部独占 |
| `[51200, 52224)` | 1024 | `scratchEvalVal`：`128 × 8` B 层级求值缓冲 | 内部独占 |
| `[52224, 53248)` | 1024 | `scratchParams`：`128 × 8` B 参数位掩码表 | 内部独占 |
| `[53248, 54272)` | 1024 | `scratchRhs`：`128 × 8` B `imax`-RHS 参数位掩码表 | 内部独占 |
| `[54272, 54400)` | 128 | `scratchSplit`：`16 × 8` B 分裂参数索引列表 | 内部独占 |
| `[54400, 55424)` | 1024 | `scratchTmAux`：`128 × 8` B 项墙/最小绑定深度工作表 | 内部独占 |
| `[55424, 56448)` | 1024 | `scratchTmAux2`：`128 × 8` B 预扫 `hasFix` 工作表 | 内部独占 |
| `[56448, 56704)` | 256 | `scratchCtx`：`32 × 8` B `Sort`-上下文（`lIdx < 128` 或 `65536` 哨兵） | 内部独占 |
| `[56704, 59776)` | 3072 | `scratchLevelTmp`：`128 × 24` B 类型检查拷贝与动态追加的 `succ`/`imax` 节点 | 内部独占 |
| `[59776, 59784)` | 8 | `scratchNextLvl`：当前 `scratchLevelTmp` 长度计数器 | 内部独占 |
| `[59784, 60312)` | 528 | `scratchSortOut` + 递归深度 `0..32` 独立输出槽（每层 16 字节：`l1` / `l2`） | 内部独占 |
| `[60312, 65536)` | 5224 | 保留未用 | 只读零区 |

### 节点二进制编码（Little-Endian `u64`）

- **`LevelNode`（24 字节 = 3 × `u64`）**：`[tag, a, b]`
  - `0 = zero`，`1 = param(a < 16)`，`2 = succ(a < i)`，`3 = max(a < i, b < i)`，`4 = imax(a < i, b < i)`。
- **`TmNode`（32 字节 = 4 × `u64`）**：`[tag, a, b, c]`
  - `0 = Var(a)`，`1 = Sort(a < numLvl)`，`2 = Const(a)`，`3 = Ind(a)`，`4 = Pi(a < i, b < i)`，`5 = Lam(a < i, b < i)`，`6 = App(a < i, b < i)`，`7 = Let(a < i, b < i, c < i)`，`8 = Fix(a < i, b < i)`，`9 = Ctor(a, b)`，`10 = Rec(a)`。
- **三值返回约定**（用于判定类 API：`level_can_be_zero`, `level_leq_dec`, `level_eq_dec`, `level_is_always_zero`, `tm_wall_ok`, `tm_is_closed`, `tm_prescan_item`, `xing_check_prop_type`, `xing_check_sort_eq`）：
  - `0` = 输入非法、溢出、超出静态容量/深度或不在 P3-A 支持片段内（**fail-closed**）；
  - `1` = 输入合法但判定为**否 / 拒绝**；
  - `2` = 输入合法且判定为**是 / 通过**。

---

## 4. 核心已证定理（全部 `#[]` 零公理）

1. **字节码编解码与结构安全（`XingWasmModule.lean`）**：
   - `verifiedXingWasm_wf : moduleWf verifiedXingWasmModule`
   - `verifiedXingWasm_zero_imports`：解码后的 section ID 序列不含 import section (`2`)；
   - `verifiedXingWasm_roundtrip : decodeModule verifiedXingWasmBytes = some verifiedXingWasmModule`；
   - `verifiedXingWasm_zero_floats : scanWasmZeroFloat verifiedXingWasmBytes = true`。
2. **20 个导出函数的 `execModule` 逐比特精化**：
   - `verifiedXingWasm_refines_wallValid` .. `verifiedXingWasm_refines_wallItemAdmitOk`；
   - `verifiedXingWasm_refines_validateLevelDag`, `_levelEval`, `_levelCanBeZero`, `_levelLeqDec`, `_levelEqDec`, `_levelIsAlwaysZero`；
   - `verifiedXingWasm_refines_validateTmDag`, `_tmWallOf`, `_tmWallOk`, `_tmIsClosed`, `_tmPrescanItem`；
   - `verifiedXingWasm_refines_xingCheckPropType`, `_xingCheckSortEq`。
3. **语义可靠性与端到端定理**：
   - `verifiedXingWasm_levelLeqDec_sound` / `verifiedXingWasm_levelEqDec_sound` / `verifiedXingWasm_levelIsAlwaysZero_sound`；
   - `verifiedXingWasm_xingCheckPropType_sound` / `verifiedXingWasm_xingCheckSortEq_sound`；
   - `verifiedXingWasm_bytecode_endToEnd_sound`：直接从字节序列 `verifiedXingWasmBytes` 解码出模块 `mod`，证明零导入、零浮点，且其 `xing_check_prop_type` 与 `xing_check_sort_eq` 返回 `2` 时分别推出 `DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort .zero)` 与 `DHasType env sig w [] (decodeTm lvls tms rootIdx) (.sort (decodeLevel lvls expectedLvl))`。

---

## 5. 可信计算基（TCB）诚实边界

按 [`B-TCB` / `B-INPUT`](../TCB-ASSUMPTIONS.zh.md) 与项目求真原则，以下边界必须明确声明，不得以形式化证明替宿主机背书：

1. **已由 Lean 4 核验证的部分**：`WasmAst` / `WasmSemantics` / `WasmCodec` 下的模块良构性、零导入、零浮点、编解码往返、20 导出函数的操作语义精化，以及返回 `2` 时的 `XingUnifiedMeta` / `XingDesc` / `XingDescTyping.DHasType` 语义可靠性（全部依赖集合为空 `#[]`）。
2. **位于 Lean TCB 之外的部分**：
   - Lean 4.30 编译器/内核自身；
   - 宿主 WebAssembly 运行时（Node.js / V8 引擎及其 JIT/解释器）、操作系统与 CPU 硬件；
   - `WasmSemantics` 形式语义模型与 W3C WebAssembly 1.0 规范之间的一致性（由 Node/V8 `WebAssembly.validate` 与三方差分测试做经验交叉校验，而非在 Lean 内证明）；
   - 独立的 Rust `daoli-wen-li` 二进制与 Python 发射/测试脚本；
   - 调用方将外部 AST 编码为线性内存 `LevelNode`/`TmNode` DAG 的桥接代码（编码层本身未经形式化，但模块对所有 DAG 结构不变量、边界与溢出均在 WASM 内 fail-closed 检查）。

---

## 6. 实测验证摘要

> 注：按本机共享资源纪律，以下为聚焦检验结果；**本机未运行**全量 `./lakew build`、`Dao.Test.Axioms` 全树检查及全量仓库单元测试套件。

- **Lean 模块构建**：`cd formal && ./lakew build Dao.Alignment.Runtime.XingWasmModule` → **PASS**（38 jobs，0 errors，0 warnings）。
- **单遍零公理审计**：以 `Dao.Test.Audit.audit` 对 `Dao.Alignment.Runtime.XingWasmModule` 及其全部传递依赖执行与 `Dao.Test.Axioms` 同构的单遍全声明扫描（含 private、auto-gen、ctor、recursor、aux、opaque）→ **`PASS: strictZero=14069, legacyInjEq=0 (zero exemptions!), modules=37`**（临时审计脚本运行后已删除）。
- **架构检查**：`python3 -B -O formal/scripts/check_architecture.py` → **PASS**（0 错误；8 个新模块已接入 `Dao.Alignment.lean` 与 `formal/INDEX.md`）。
- **字节码发射与校验**：`python3 -B -O wen/scripts/emit_verified_xing_wasm.py --json` → **`bytes=5858`**, `sha256=bc973ef86dd18a0389d73529760b6747ed69234d1cc5a2a27d0dc8af9a3d7e0c`, `exports=21` (`20` funcs + `memory`), `memory=1 page (65536 B)`, `zero_imports=true`, `zero_floats=true`, `webassembly_validate=true`。
- **三方差分对拍**：`python3 -B -O wen/scripts/verify_verified_xing_wasm.py --json` → **`ok=true`, `mismatches=0`**：
  - 覆盖全部 **20/20** 导出函数、共 **1226** 条核心与对抗 fail-closed 用例（Node/V8 WASM ↔ Lean `#[]` 规约逐比特一致，且全部 `xing_check_prop_type`/`xing_check_sort_eq` 接受样本同步经 `XingDescCheck.dCheckFuel` 交叉核验，调用方内存 `[28000, 32768)` 哨兵零污染）；
  - 实时接入 Rust `daoli-wen-li` / `daoli-wen-referee`（`xing_shared_vectors`），编码全部 **23** 条 P3-A 可表示共享中性 AST 向量（**14** 条接受向量闭项与墙门全过、**4** 条墙/`FixOutsideYun` 拒绝一致、**1** 条自由变元拒绝一致、**6** 条 `Sort`/`Pi` 宇宙类型判定三方完全一致，**0 分歧**）。
