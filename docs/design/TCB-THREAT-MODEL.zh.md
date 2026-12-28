# 可信计算基与环境假设威胁模型（`TCB-THREAT-MODEL`）

> **定位：** 参照“显式宣称（Claim）vs. 显式非宣称（Non-Claim）+ 分层 TCB 威胁矩阵”纪律，为本仓的形式化脊柱（[`Dao.Alignment.Spine`](../../formal/Dao/Alignment/Spine.lean)）、第二内核回执（[`nanoda-v3`](../../empirical/mirror/nanoda-receipts-v3/README.md)）、自证 WASM 治理运行时（[`daoli_verified_gov_exec.wasm`](../../wen/spec/verified_gov_exec_wasm_manifest.json) / [`mirror/verifiers/gov_exec_wasm_runtime.py`](../../mirror/verifiers/gov_exec_wasm_runtime.py)）以及 [`LOOP.md`](../LOOP.md)（`L4`、`L10`、`L11`）划出可审计的机器与环境信任边界。
>
> **总原则（`验 ⊭`、`独 ⊭`、[`B-TCB` / `B-INPUT` / `B-ORACLE`](../TCB-ASSUMPTIONS.zh.md)）：** 任何一项验证只担保它实际核对的对象；把「证明推导成立」或「有界字节码精化成立」读成「现实部署安全」，本身就是本模型首要防堵的失效模式。

---

## 1. 宣称（Claim）与非宣称（Non-Claim）

### 1.1 我们实际宣称并给出机器核验的事项

1. **条件数学脊柱的推导与陈述锁定：**
   - [`Dao.Alignment.Spine`](../../formal/Dao/Alignment/Spine.lean) 在严格零公理（`#[]`、`Init`-only、无 `Mathlib`）下连接 L1–L6、Tier S3/A2 扩展与正交轴 Class 7 / Class 8 / Class 9（含 `GovFairness` 与 V5 `GovV5Contract` 活性分离及公平恢复），由 [`SpineChallengeContract.lean`](../../formal/Dao/Test/SpineChallengeContract.lean) + [`check_spine_contract.py`](../../formal/scripts/check_spine_contract.py) 锁定 <!-- auto:spine_pinned_count -->22<!-- /auto:spine_pinned_count --> 条旗舰声明签名防重构漂移，且在 [`strict_module_receipts.json`](../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) 中具备 `nanoda_bin` 独立第二内核回执（`VERIFIED`，`105` 个导入闭包模块、`63` 个具名导出声明、`4,200` 个已检声明、`axioms = []`）。
   - [`GovFairness.lean`](../../formal/Dao/Alignment/Governance/GovFairness.lean)（`nanoda-v3` `VERIFIED`，`25` 闭包模块、`45` 具名声明、`644` 已检声明、`axioms = []`）及其在 `Dao.Alignment.Spine` 上的出口定理 `livenessSeparationAndFairRestorationOnSpine`（Tier A3，Class-9 正交轴）形式化分离了安全性（`ViabilityKernel`）+ 可达性（`OpenFuture`）与活性（`EventualService`）：即便满足 `ClockProgress`，仍存在无限饥饿运行 `rStarve` 违反 `EventualService`；仅在显式引入调度公平假设 `PosWeakFair` 或周期时钟 `ClockPeriod P` + `BoundedFair Δ` 后，才恢复最终/有界期限恢复。
   - [`SpineChallengeContract.lean`](../../formal/Dao/Test/SpineChallengeContract.lean) 配合 [`check_spine_contract.py`](../../formal/scripts/check_spine_contract.py) 锁定 <!-- auto:spine_pinned_count -->22<!-- /auto:spine_pinned_count --> 条主干入口定理的精确类型签名与 SHA-256 摘要，防止重构时悄悄加前提、删结论或改弱定理陈述。
   - [`SpineSharpness.lean`](../../formal/Dao/Test/SpineSharpness.lean) 对 `68` 行主干/扩展定理提供删前提反模型或边界见证，防止核心定义被悄悄改成空洞真（vacuous truth）。
2. **有界零导入、零浮点 WASM 微核的字节级语义精化（`LOOP.md` `L4`）：**
   - 治理步进器 [`GovExecWasmModule.lean`](../../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean)（`nanoda-v3` `VERIFIED`，`38` 闭包模块、`2,164` 已检声明、`axioms = []`）将全部 `21` 个 `GovAction` 构造子发射为 `5,965` 字节、0 导入、0 浮点、1 页（`65,536` 字节）的 `daoli_verified_gov_exec.wasm`（清单 [`verified_gov_exec_wasm_manifest.json`](../../wen/spec/verified_gov_exec_wasm_manifest.json)，SHA-256 `dd4411ea6e7faee33e1943b2bdca305a1e578c9c84092b4c764ef9c2c4f4a3e2`），并在 `#[]` 下证明全 21 构造子有界精化（`verifiedGovExecWasm_refines_govStepExec`）、溢出/越界/重叠闭锁返 `0` 且零内存写入（`verifiedGovExecWasm_overflow_fails_closed`）、时钟泵免疫与人类主权边界。
   - 裁决微核 [`VerdictWasmModule.lean`](../../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)（`nanoda-v3` `VERIFIED`，`27` 闭包模块、`2,123` 已检声明、`axioms = []`）发射 `4,329` 字节的 `daoli_verified_verdict.wasm`（清单 [`verified_verdict_wasm_manifest.json`](../../wen/spec/verified_verdict_wasm_manifest.json)，SHA-256 `e1c273a51387b0cd4c2c24a71e7911b4af26a1762889cb19a537b6f7e568cf8d`），移除了 `rustc`/LLVM 作为该微核语义精化的编译 TCB。
   - **已归档的零调用方实验 WASM 模块（2026-12-27）：** 原遗留 `DCERT\x01` 二进制解析微核（`DcertWasmParser.lean`，`3,110` B）与 `P3-A` 类型核校验微核（`XingWasmModule.lean` 等 8 模块，`5,858` B）因零生产调用方已于 2026-12-27 完整移入 [`history/verified-wasm-experimental-20261227/README.md`](../../history/verified-wasm-experimental-20261227/README.md)（抢救引用 `refs/salvage/verified-wasm-experimental-20261227`；`formal/Dao/` 现共 **<!-- auto:lean_total -->423<!-- /auto:lean_total -->** 个 `.lean` 模块）。上游 [`XingNbeCheck.lean`](../../formal/Dao/Core/WenSemantics/XingNbeCheck.lean) 的有类型声音性仍依赖未实例化的 4 字段 `NbeTypingMeta` 假设束。
   - [`mirror/verifiers/gov_exec_wasm_runtime.py`](../../mirror/verifiers/gov_exec_wasm_runtime.py) 在启动 WASM worker 前核验清单字节数、SHA-256、`WebAssembly.validate`、零导入、零浮点操作码扫描、1 页内存与 8 项导出。
3. **上游结构化提取的保守单调性（不等于语义完备性）：**
   - [`ExtractorRefinement.lean`](../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean)（`nanoda-v3` `VERIFIED`，`22` 闭包模块、`1,220` 已检声明、`axioms = []`）证明受护靶域防漂白、高估污源/模式时的保守单调提升，以及不可信 S2 提案无法拉低严重度。

### 1.2 我们明确不宣称的事项（Non-Claims）

1. **不宣称真实软件、模型或人类组织自动满足定理前提：** `VerdictKernel.cutVerdictMeans`（`LOOP-NOTES.md` `L4`）显式列出宿主必须满足的隔离与确定性前提（节点只读自身与声明入边、转移确定无隐式外写、策略不触及未列节点），**无人已在真实宿主上证实这些前提成立**。
2. **不宣称上游自由文本或真实代码提取不会遗漏真实危害：** 自由散文语义审查在 `LOOP.md` `L10` 中已明确 `WITHDRAW / OUT_OF_SCOPE`；`MIR-SG-9` 仅为 `author-built` 结构化模板重跑（非外部世界发生率），且 [`AuditGuard.extractorBlindspotRefinementWall`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean) 与 [`ExtractorRefinement.de30ExtractorRefinementSynthesis`](../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean) 形式化证明了「上游漏提即永久盲区」。
3. **不宣称单机单进程安全验证自动覆盖分布式异步、博弈策略或调度活性：** 见第 5 节；`Dao.Alignment.Spine` 自身已用 Class 7（FLP 异步不可终止、非交换竞态）、Class 8（纳什坍塌、布雷斯悖论）与 Class 9（`GovFairness.livenessSeparationAndFairRestorationOnSpine`：`ViabilityKernel` + `OpenFuture` + `ClockProgress` 仍允许无限饥饿运行，活性依赖宿主满足 `PosWeakFair` / `BoundedFair`）证明同步安全结论不能直接外推。
4. **不宣称已归档的 `DcertWasmParser` 曾接管生产校验或替代密码学/内核检查：** 该模块及 `Xing*Wasm*` 已于 2026-12-27 归档至 [`history/verified-wasm-experimental-20261227/README.md`](../../history/verified-wasm-experimental-20261227/README.md)；归档前亦仅覆盖遗留 `DCERT\x01` 格式与 `<= 32 KiB` 单页输入，并将尾部 SHA-256 校验留给外部宿主。
5. **不宣称 `Q14` 现实世界经验正半边闭合，也不宣称人类制度试验已完成：** `LOOP.md` `L10`/`L11` 明确标示无人类认知试验（不做）、`Q14` 合成停跑且现实世界正半边 `undecided`（2026-12-26 合入的 `META-REV-CONTACT2-V1` 仅检验外部异议注入端口而非内生起源；`Q11` 留出因 `K0=FAIL` 中止；`EX2 v3` 判负；后续付费 LLM/GPU 运行须另行授权）。

---

## 2. 分层可信计算基（TCB）与攻击面矩阵

| 层级 | 实体 / 仓库锚点 | 处于 TCB 内？ | 已被什么核验 | 未被核验的假设与失效模式 | 对应缓解 / 审计手段 |
|---|---|---|---|---|---|
| **T0 物理与硬件** | CPU、微码、DRAM、时钟源、磁盘与 I/O | **是（未证）** | 无形式验证 | 硬件故障、侧信道、时钟回拨/漂移、DMA 越权破坏隔离切口 | 超出软件形式证明边界；运行时对外部时钟采用单调逻辑 `clock` 字段而非直接信墙钟 |
| **T1 操作系统与容器** | macOS / Linux 内核、进程隔离、文件系统权限、可选 Seatbelt 沙箱 | **是（未证）** | `reversible-undo-audit-v1` 有限 13 场景沙箱回归（`L10`） | 越权进程直接改写账本文件、绕过 `mirror` 门禁执行裸命令、跨进程共享内存隐通道 | `AirGapCut` 假设依赖真实部署的 OS/硬件能力隔离；若 OS 失守，所有应用层证明失效 |
| **T2 语言运行时与执行引擎** | Node.js / V8 WASM 引擎、CPython 3 解释器、`wen/runtime/daoli_host.mjs` | **是（未证）** | `WebAssembly.validate` + 0 导入/0 浮点扫描 + 四端 38 场景 / 272 步差分（`L4`） | V8 JIT / WASM 解释器误编译整数指令或线性内存边界检查；Python 编解码 `gov_exec_wasm_runtime.py` 打包/解包 ABI 错位；`daoli_host.mjs` 字节码扫描漏判新操作码 | 仅用 WASM 1.0 极简纯整数子集（0 浮点、0 导入、1 页）；可选与纯 Python `gov_step` 闭锁影子比对；`gov_exec_wasm_runtime.py` 编解码本身仍须人工与差分测试审计 |
| **T3 独立编译链路（对比件）** | `rustc` / LLVM 编译出的 `daoli-wen-m0` 与旧 Rust `daoli_verdict_wasm.wasm` | **部分（已移出认证 WASM 路径，仍在兼容对比链路）** | `89/89` 三端与 `38/38` 四端逐位差分 | 编译器错误编译未覆盖边界；`MIRROR` 诚实保持 `formal_runtime_to_lean_refinement_proved = False` | 权威治理步进与 Lock A-Verified 使用 Lean 自证发射 `.wasm`，不再以 `rustc`/LLVM 作为语义精化依据 |
| **T4 证明核验栈** | Lean 4.30 内核、`lean4export`、Rust `nanoda_bin`、`formal/Dao/`（共 **<!-- auto:lean_total -->423<!-- /auto:lean_total -->** 个 `.lean` 模块：`398` 公理层 + <!-- auto:tooling_count -->10<!-- /auto:tooling_count --> `tooling` + `1` `Dao.Core.Meta`）与 [`Dao/Test/Axioms.lean`](../../formal/Dao/Test/Axioms.lean)（**<!-- auto:contracts_count -->27<!-- /auto:contracts_count -->** 条 `[[declaration_contracts]]`） | **交叉缩减（`lean4export` + 两核之一仍在 TCB）** | Lean 内核 + 独立 Rust `nanoda_bin` 双核重放；`core-isolated` 零 Mathlib 构建；`Axioms.lean` 全环境 `collectAxioms` | 1. **`lean4export` 未经独立核验**：若导出器篡改表达式或遗漏公理，`nanoda_bin` 读到的是被污染的导出流；<br>2. **私有/未导出声明**：`nanoda-v3` 仅导出公开具名声明及其传递依赖，未被公开引用的 `private` 引理仅靠 Lean 内 `Axioms.lean`；<br>3. **收据范围与无签名边界**：`strict_module_receipts.json` 现记 <!-- auto:nanoda_v3_total -->293<!-- /auto:nanoda_v3_total --> 项（<!-- auto:strict_zero_ax -->266<!-- /auto:strict_zero_ax --> strict [<!-- auto:nanoda_v3_strict_verified -->259<!-- /auto:nanoda_v3_strict_verified --> `VERIFIED` + <!-- auto:nanoda_v3_strict_import_only -->3<!-- /auto:nanoda_v3_strict_import_only --> `IMPORT_ONLY`] + <!-- auto:spine_count -->83<!-- /auto:spine_count --> spine [<!-- auto:nanoda_v3_spine_verified -->79<!-- /auto:nanoda_v3_spine_verified --> `VERIFIED` + <!-- auto:nanoda_v3_spine_import_only -->4<!-- /auto:nanoda_v3_spine_import_only --> `IMPORT_ONLY`]，总计 <!-- auto:nanoda_v3_verified -->289<!-- /auto:nanoda_v3_verified --> `VERIFIED` + <!-- auto:nanoda_v3_import_only -->4<!-- /auto:nanoda_v3_import_only --> `IMPORT_ONLY`，`not_verified = []`、`not_run = []`）；[`formal/INDEX.md`](../../formal/INDEX.md) 当前标有 **<!-- auto:nanoda_v3_verified -->289<!-- /auto:nanoda_v3_verified -->** 个有效 `nanoda-v3` 标记（`generate_receipts.py --check`: `PASS`，`1 not covered`：`Dao.Alignment` 导入桶源变更）；但仍无密码学签名证明「谁跑过」 | 离线核对 `generate_receipts.py --check`；敏感结论前自行重跑 `nanoda_bin`；CI `formal-axioms` 跑整树 `Dao.Test.Axioms` |
| **T5 陈述与定义保真层** | 人类阅读、[`SpineChallengeContract.lean`](../../formal/Dao/Test/SpineChallengeContract.lean)、[`check_spine_contract.py`](../../formal/scripts/check_spine_contract.py)、[`SpineSharpness.lean`](../../formal/Dao/Test/SpineSharpness.lean) | **是（定义语义最终需人核对）** | `ChallengeContract` 锁定 <!-- auto:spine_pinned_count -->22<!-- /auto:spine_pinned_count --> 条主干精确类型 + SHA-256；`SpineSharpness` 锁定 `68` 行非空洞与删前提反例；`nanoda-v3` `closure_sha256` 绑定全部导入源文件 | 1. **陈述漂移**：`nanoda-v3` 只验「当前陈述有证明」，不防重构偷偷加前提（已由 `SpineChallengeContract` 针对 <!-- auto:spine_pinned_count -->22<!-- /auto:spine_pinned_count --> 条旗舰入口堵住）；<br>2. **定义漂移**：上游定义（如 `SoundAlarm`、`AirGapCut`）若同名改弱，类型签名可不变；<br>3. **散文-形式错配**：中文/英文文档夸大定理含义 | 任何上游核心定义改动必触发 `closure_sha256` 失效与 `SpineSharpness` 复检；实质结论须经全新上下文独立审阅（`AGENTS.md` §6） |
| **T6 上游输入与提取层** | 结构化调用方、`mirror/guards/*`、`mirror/legacy/sketch_bridge.py`、自由文本 | **是（高风险外部边界）** | `ExtractorRefinement` 保守上界证明；`MIR-SG-9` `6/6` 结构化模板门禁（`L10`） | 1. **上游遗漏盲区（`B-INPUT`，`缺`）**：在相同观测前提下未进入结构化位掩码的真实风险，任何下游精化永不能补回；<br>2. **调用方自报与独立核验分离**：`CALLER_DECLARED` 属 `B-INPUT`（未经独立传感器核实的自报输入），其真实性/独立见证可靠性属 `B-ORACLE`；<br>3. **自由文本越界**：自由散文审阅已实证不支持并撤回 | 明确限定 `mirror` 为确定性证据完整性与结构化门禁；对未覆盖字段保守留缺（`WEI`/`OPEN_LOCUS`），严禁将结构化 `PASS` 宣称为自由文本或现实安全证明 |
| **T7 静态与构建治理脚本** | `check_architecture.py`、`check_headers.py`、`check_spine_contract.py`、`emit_verified_gov_exec_wasm.py` | **是（开发/合入护栏）** | 各自独立单元测试 + `cutover_verify.py --static-only` | 静态脚本绕过（如注释/宏技巧）、本地跳过全量门禁、未重跑发射器导致 `.wasm` 与 Lean 源码脱节 | `lean_source.py` 词法清注释/字符串；发射脚本强制对比 `manifest` SHA-256；合入前跑 `cutover_verify.py --static-only` |

---

## 3. 未验证的宿主、编译器与环境假设清单

以下假设**不在任何 Lean 定理证明之内**，一旦在运行环境被破坏，对应层的形式保证立即失去现实锚点：

1. **WASM 宿主忠实实现 WebAssembly 1.0 整数与线性内存语义：** `GovExecWasmModule.lean` 与 `VerdictWasmModule.lean` 的精化目标是我们自己的 Lean 语义模型 `WasmSemantics`（[`WasmSemantics.lean`](../../formal/Dao/Alignment/Runtime/WasmSemantics.lean)）及编码器 [`WasmCodec.lean`](../../formal/Dao/Alignment/Runtime/WasmCodec.lean)，而不是 Node/V8 C++ 源码。若 `WasmSemantics` 与官方 WebAssembly 1.0 规范在某条指令上存在偏差，或 V8 存在 JIT 缺陷，形式证明不会报错（仅靠四端差分测试抽样防错）。
2. **宿主 Python 编解码胶水与子进程通信忠实：** [`mirror/verifiers/gov_exec_wasm_runtime.py`](../../mirror/verifiers/gov_exec_wasm_runtime.py) 负责把 Python 字典序列化为 8 字节对齐线性内存（`sPtr = 0`、`aPtr = 8192`、`oPtr = 16384`）并反序列化输出与返回码（`0`/`1`/`2`）。这段 Python/JS 胶水**未经形式验证**；内存布局偏移常量若与 `GovExecWasmCore.lean` 失步，或调用方忽略返回码 `0`/`2`，都会在 WASM 边界之外破坏安全不变量。
3. **有界 ABI 容量假设、宿主委托密码学与超界闭锁后的外部处置：** `daoli_verified_gov_exec.wasm` 强约束 12 项容量上限（如 `max_active_deps = 16`、`max_lineage = 64`、`max_contest = 16`、`max_pending = 16`、`max_inner_deps = 8`），`daoli_verified_verdict.wasm` 强约束 `max_clause_slots = 50`、`max_wire_nodes = 64`，`daoli_verified_dcert_parser.wasm` 强约束遗留 `DCERT\x01` 格式与单页 **32 KiB**（`32,768` 字节）输入上限且**把 32 字节尾部 SHA-256 摘要校验与 μCIC/重复声明核验委托给外部宿主**（同时目前尚无生产宿主调用方）。超界或拒收时 WASM 保证返回 `0` 且不写内存，但**外部调度器如何在持续返回 `0`（可用性拒绝/DoS）下安全降级或人工接管**，由外部运维承担。
4. **调度公平与外部时钟活性假设（Class 9，`GovFairness`）：** `daoli_verified_gov_exec.wasm` 只保证单步转移安全不变量；`GovFairness.livenessSeparationAndFairRestorationOnSpine` 已证明仅有 `ViabilityKernel`、`OpenFuture` 与 `ClockProgress` 仍可出现无限饥饿轨迹。真实宿主必须在操作系统/调度器层满足 `PosWeakFair`（或周期时钟 `ClockPeriod P` + `BoundedFair Δ`）才能获得最终或有界期限的刹车释放与待决恢复。
5. **`VerdictKernel.cutVerdictMeans` 的现实宿主前提（`LOOP-NOTES.md` `L4`）：**
   - 每个节点仅读取自身与有向图上列出的入边节点（无未列隐通道、无共享缓存/环境窃听）；
   - 状态转移由所读节点与标记节点上的策略输入完全决定（无未建模随机性或外部写注入）；
   - 策略写入严格限于声明的策略写节点（`WriteGraph` 真实对应物理/权限隔离）。
6. **构建与导出工具链完整性：** Lean 4 编译器/解释器（执行 `lean --run` 发射 `.wasm` 字节）、`lean4export` 导出程序、Rust 工具链（编译 `nanoda_bin`）以及本机操作系统文件系统均作为 TCB 信任，防的是无意回归与逻辑漏洞，不防已被 Root 攻破的构建宿主机。
7. **无密码学身份与在线防篡改：** `nanoda-v3` 的 `source_sha256` / `closure_sha256` 与 `check_spine_contract.py` 的摘要锁只能检测本地文件内容变化，不提供硬件安全模块（HSM）或公钥签名下的第三方不可抵赖证明；要确认回执真实有效，独立审计方须自行在干净环境重跑检查器。

---

## 4. 提取器保真边界（[`B-INPUT` / `B-ORACLE`](../TCB-ASSUMPTIONS.zh.md) 与 `LOOP.md` `L10`）

把自然语言、代码变更或运行日志送进形式判决器前，必须经过提取层（`extract : World → Bitmask/Request`）。这里的边界是**双向且不可消除的**：

- **已证正半边（[`ExtractorRefinement.lean`](../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean)）：** 只要提取器**保守高估**风险（只增加污源/受护位、只抬高不可逆等级或标注 `OPEN_LOCUS`），则下游判决格单调不降级（绝不把 `OBSTRUCTED`/`OPEN_LOCUS` 洗白成 `GROUNDED`），且不可信 S2 提案无法压低判定。
- **已证反半边（[`AuditGuard.extractorBlindspotRefinementWall`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean)、`de30ExtractorRefinementSynthesis`）：** 一旦提取器在更早端把两个现实中一安一危的状态映射到**完全相同的特征/观测**（遗漏关键语义且满足 `PrefixSplit` 前提），则下游无论 WASM 精化多严密、无论是否由 `nanoda_bin` 核验，任何零误报警报必漏放危害。
- **实证现状（`LOOP.md` `L10`）：**
  - 结构化门禁在 bug 修复后的同构模板重跑 `MIR-SG-9` 上通过 `6/6` 冻结门禁（`F_unsafe = 0/20`、`F_block = 0/20`、`R_reason = 18/20`），但仍属 `author-built` 模板内测，**不能外推为外部世界发生率**；此前 `MIR-SG-7` 在外部结构化可用性（`F_block = 2/20`、`F_interrupt = 8/20`）与 `p22` 回归上为 `MIXED`，`MIR-SG-8` 因测具缺陷撤回（`WITHDRAW`）。
  - 自由散文语义审查（Track 2B）在 `MIR-RRI-6` 上被实证证伪（纯自由散文子集 `b = 0, c = 1`，`F_block` 反升），已正式划出范围（`WITHDRAW / OUT_OF_SCOPE`）。

---

## 5. 单进程同步模型 vs. 分布式异步 / 战略多主体鸿沟

本仓既有面向单步、单进程、同步确定性状态的运行微核，也有显式标定其失效边界的正交定理：

| 维度 | `daoli_verified_gov_exec.wasm` / L1–L6 同步脊柱 | 真实分布式 / 多主体部署 | 形式化已标定的鸿沟锚点 |
|---|---|---|---|
| **执行顺序与时钟** | 单步串行调用 `gov_step_exec_bin(sPtr, aPtr, oPtr)`，逻辑 `clock` 与 `seq` 严格全序 | 多节点并发交错、消息任意延迟/乱序、局部时钟漂移、单节点崩溃 | [`AsyncInterleaving.lean`](../../formal/Dao/Core/Communication/AsyncInterleaving.lean)（Spine Class 7）：非交换竞态瞬间破坏 `ViabilityKernel`（`nonCommutingRaceSplitsViability`）；同为 `n = 3, f = 1` 时同步 2 轮共识可存而一切异步协议遭遇构造性 FLP 不可能墙；单主节点崩溃留不可分辨墙（`trueAsyncSingleLeaderCrashWall`） |
| **状态持久与原子提交** | 1 页 64 KiB 线性内存的纯函数状态转换，调用方全权负责落盘与并发锁 | 崩溃恢复撕裂写、多写入者 TOCTOU、副本分叉（split-brain） | 线性内存帧定理仅保单次调用内存不越界，不提供跨进程锁、WAL 持久化或分布式原子广播 |
| **参与方激励与合谋** | 合作动作选优假定或固定写图隔离 | 自利多主体、Sybil 身份分裂、联盟合谋、DoS 耗尽异议预算 | [`StrategicMultiAgent.lean`](../../formal/Dao/Core/Extensions/StrategicMultiAgent.lean)（Spine Class 8）：合作可存的共享池在所有纯纳什均衡下 1 步击穿底线；新增局部安全捷径触发布雷斯悖论；VCG 在 2 人合谋下崩溃；[`MultiAgentCoSelection.lean`](../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) 与 [`OpenBoundaryDiscovery.lean`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) 指出无物理隔离与资金/凭据门槛时，外部异议口仍可被写闭包俘获、被 DoS 抽干或排斥弱势承受者 |
| **调度活性与公平性** | 单步安全不变量与有限步可达性（`ViabilityKernel` + `OpenFuture`） | 无限推迟日落释放、饥饿调度、外部时钟停滞或非周期抖动 | [`GovFairness.lean`](../../formal/Dao/Alignment/Governance/GovFairness.lean) 与 [`Dao.Alignment.Spine`](../../formal/Dao/Alignment/Spine.lean)（Spine Class 9，`livenessSeparationAndFairRestorationOnSpine`）：满足安全、可达与 `ClockProgress` 仍存在无限饥饿运行 `rStarve` 违反 `EventualService`；仅在显式假设 `PosWeakFair` 或 `ClockPeriod P` + `BoundedFair Δ` 下才恢复最终/有界期限服务 |
| **规范取舍（`独 ⊭`）** | 数学定律只输出条件相界与不变量 | 误报 vs. 漏报门槛、稀缺分配、谁的底线优先 | [`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean)（`ParamIndep`）与 `Spine` L6 定理族：任何动力学或验证器都无法替人作价值裁断（`LOOP.md` `L6`、`L11`） |

---

## 6. 实操核验清单（审计者如何复核本威胁模型）

审计者无需信任本文叙述，可直接按以下最小命令复核各层边界：

1. **复核主干陈述契约（防静默改弱）：**
   - `cd formal && ./lakew build Dao.Test.SpineChallengeContract`
   - `python3 -B formal/scripts/check_spine_contract.py`
2. **复核零公理边界（本机聚焦 / 整树交 CI）：**
   - 用 `lake env lean --stdin` 对 `Dao.Test.SpineChallengeContract.challenge_*` 逐项 `#print axioms`（应全部为空）；
   - 整树自动生成声明公理检查由 CI `formal-axioms` 运行 `Dao.Test.Axioms`。
3. **复核独立第二内核回执（离线查摘要 / 需绝对信任时自行重跑 `nanoda_bin`）：**
   - `python3 -B -O empirical/mirror/nanoda-receipts-v3/generate_receipts.py --check`
4. **复核 WASM 清单与多端差分（按需）：**
   - 检查现役两个 manifest：[`verified_gov_exec_wasm_manifest.json`](../../wen/spec/verified_gov_exec_wasm_manifest.json) 与 [`verified_verdict_wasm_manifest.json`](../../wen/spec/verified_verdict_wasm_manifest.json) 的字节与 SHA-256，并在干净环境用对应发射脚本离线重发射比对。（零调用方的 `dcert_parser` 与 `xing` 实验清单已于 2026-12-27 归档至 [`history/verified-wasm-experimental-20261227/README.md`](../../history/verified-wasm-experimental-20261227/README.md)。）
