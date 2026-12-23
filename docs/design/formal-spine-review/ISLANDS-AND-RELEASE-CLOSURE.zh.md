# 17 个 `Dao.Analysis.*` 独立模块定性与 `full-release-verify` 发布门禁收口档案

> **定性日期**：2026-12-23 · **收口基线**：基于 `fd24d06b7c`（已在 `main` 同步落入 `.github/workflows/ci.yml` R1–R5 补丁，并核查 `formal/layers.toml`、`formal/INDEX.md`）  
> **关联文档**：[只读主干审计快照（2026-12-22）](SPINE-AUDIT-2026-12-22.zh.md) · [形式数学核（中文）](../../KERNEL.zh.md#ch10-counterparts-boundaries) · [Formal Mathematical Kernel (EN)](../../KERNEL.md#ch10-counterparts-boundaries) · [形式主干总图](../../../formal/README.md) · [自动模块总表](../../../formal/INDEX.md)  
> **检验方法**：严格遵守共享 Mac 最小检验纪律，仅做源码/配置/CI 静态审计与纯 Python 轻量架构校验（未在本机跑 `lake build`、`cargo build` 或全量测试）。

---

## 一、17 个 `Dao.Analysis.*` 纯 Mathlib 模块的正式定性与收口

### 1.1 机械现状核查（已登记、零泄漏、双向强锁）

截至当前基线，[`formal/Dao/Analysis/`](../../../formal/Dao/Analysis/) 下共 `66` 个叶/子模块，其中 `49` 个传递导入 `Dao.Core.*`，其余 **`17` 个**在向上导入闭包中含 `0` 个 `Dao.Core.*` 导入。核查 [`formal/layers.toml`](../../../formal/layers.toml) 与 [`formal/scripts/check_architecture.py`](../../../formal/scripts/check_architecture.py) 确认：

1. **零误挂 `spine`**：在 `require_explicit_spine = true` 下，全部 `17` 个模块均按目录默认归类为 **`extension`**（`0` 个在 `spine`，`0` 个进入 `[[declaration_contracts]]`，`0` 个带 `STATUS RETRACTED/NARROWED` 标记）。
2. **全部已在 `layers.toml` 显式登记且由脚本双向锁定**：[`formal/layers.toml`](../../../formal/layers.toml#L42-L64) 的 `[policy].standalone_analysis_modules` 已精确列出全部 `17` 个模块；[`check_architecture.py`](../../../formal/scripts/check_architecture.py#L672-L735) 的 `check_analysis_connectivity` 强制双向相等——任何未连通 `Dao.Core.*` 的新 `Dao.Analysis.*` 模块漏登记会直接红灯，任何后来连通 `Dao.Core.*` 或已删除的过期登记项同样直接红灯。
3. **卫生与图谱覆盖完整**：全部 `17` 个模块均通过 `Dao.Analysis` 无领域名词污染检查（`ANALYSIS_FORBIDDEN_DOMAIN_TERMS`）与零 `sorry/admit/axiom/native_decide/unsafe` 静态检查；全部 `17` 个均已录入 [`wen/atlas/dynamics_catalog.json`](../../../wen/atlas/dynamics_catalog.json) 与 [`wen/spec/native_def_graph_audit.json`](../../../wen/spec/native_def_graph_audit.json)，其中 `10` 个在 [`wen/spec/lean_anchor_registry.json`](../../../wen/spec/lean_anchor_registry.json) 有直接声明锚点。
4. **连带核销 9 项 `layers.toml` 降级候选**：[2026-12-22 主干审计](SPINE-AUDIT-2026-12-22.zh.md) §3 曾列出 `9` 个可安全降级为 `extension` 的叶模块（`CausalPoset`、`ChoiceScope`、`HeytingCoproduct`、`JointChoice`、`MacroUnit`、`CrossModelResourceControl`、`GovFairness`、`GatedRuntime`、`ExtractorRefinement`），核查确认这 **`9` 个模块目前在 `formal/layers.toml` 中已全部落实为 `"extension"`**。

### 1.2 17 个模块的逐个分类定性表（四类功能谱系）

| 谱系 | 模块（全部为 Rank-1 `extension` · Mathlib 3-ax） | 行数 | Lean 内部/下游消费关系 | 仓库文档 / 论文 / 图谱引用 | 核心定理锚点 | 正式定性与处置 |
|---|---|---:|---|---|---|---|
| **A. 下游已桥接核心的几何/量子基底（3）** | [`Geometry.RenouNetwork`](../../../formal/Dao/Analysis/Geometry/RenouNetwork.lean) | 907 | **被下游桥模块导入**：[`QuadraticToRebitBridge`](../../../formal/Dao/Analysis/Geometry/QuadraticToRebitBridge.lean)（接 `Dao.Core.Number.ComplexAlgebra`）、[`MultiBodyChirality`](../../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean)（接 `Dao.Core.Structure.SymmetryComposition`） | `QUANTUM-AND-RECONTACT.zh.md`、`number-from-li/README.zh.md`、`docs/design/README.md`、`wen/atlas/laws.json`、anchor registry | `renouComplexNetworkAttainsSixSqrtTwo`、`renouComplexStrictlyBeatsEveryRealNetwork` | **永久保留独立基底**。依赖方向本就应为自底向上（纯 Mathlib 定理被桥模块导入核心），强行向上导入 `Dao.Core` 会制造循环依赖或颠倒层级。 |
| **A** | [`Geometry.SignalDimension`](../../../formal/Dao/Analysis/Geometry/SignalDimension.lean) | 299 | 被 `ReturnDimension` 导入 | `INFORMATION-AND-TIME.zh.md`、atlas、anchor registry | `Splits.bound`、`capacity`、`hiddenDimensions` | **永久保留独立基底**（经 `ReturnDimension → CarrierReadout` 间接地由核心连通模块消费）。 |
| **A** | [`Geometry.ReturnDimension`](../../../formal/Dao/Analysis/Geometry/ReturnDimension.lean) | 203 | 导入 `SignalDimension`；**被下游桥模块导入**：[`CarrierReadout`](../../../formal/Dao/Analysis/Geometry/CarrierReadout.lean)（同导 `QuantumRelativeEntropy`，后者连通 `Dao.Core`） | `QUANTUM-AND-RECONTACT.zh.md`、atlas | `steeringOfRotations`、`dimension`、`quarterStable` | **永久保留独立基底**。与 `RenouNetwork` 同理，下游已通过 `CarrierReadout` 完成与核心连通层的对接。 |
| **B. 连续经典/场论物理与辛力学扩展（5）** | [`Dynamics.SymmetryFlowBridge`](../../../formal/Dao/Analysis/Dynamics/SymmetryFlowBridge.lean) | 679 | 被 `LieAlgebraDynamics` 导入 | `STRUCTURES-AND-DYNAMICS-MAP.zh.md`、`wen/atlas/laws.json`、anchor registry | `equivariantProjectionDecouplesDynamics`、`rotationalNormConserved`、`dissipativeScalingBreaksNorm` | **保留独立 Rank-1 物理数学扩展**。连续群表示/流理论属实分析领域，不强接离散秩 0 核心；防火墙：仅限显式假设下成立，不借 `#[]` 声望。 |
| **B** | [`Dynamics.LieAlgebraDynamics`](../../../formal/Dao/Analysis/Dynamics/LieAlgebraDynamics.lean) | 651 | 导入 `SymmetryFlowBridge`；被 `SymplecticPoisson` 导入 | `STRUCTURES-AND-DYNAMICS-MAP.zh.md`、atlas | `commutantLieSubalgebra`、`so3LieAlgebraAndNonCommutingFlows` | **保留独立 Rank-1 物理数学扩展**（矩阵指数流与 `so(3)` 李代数）。 |
| **B** | [`Dynamics.NoetherConservation`](../../../formal/Dao/Analysis/Dynamics/NoetherConservation.lean) | 671 | 被 `SymplecticPoisson` 导入 | `STRUCTURES-AND-DYNAMICS-MAP.zh.md`、`wen/atlas/laws.json`、anchor registry | `rotationSymmetryConservesAngularMomentum`、`autonomousLagrangianConservesEnergy`、`brokenSymmetryNonConserved` | **保留独立 Rank-1 物理数学扩展**（赋范空间光滑拉格朗日 Noether 守恒）。 |
| **B** | [`Dynamics.SymplecticPoisson`](../../../formal/Dao/Analysis/Dynamics/SymplecticPoisson.lean) | 637 | 导入 `LieAlgebraDynamics`、`NoetherConservation` | `STRUCTURES-AND-DYNAMICS-MAP.zh.md`、`WEN-CANON-ATLAS.zh.md`、atlas | `symplecticLinearFlowPreservesOmega`、`dampedOscillatorNotHamiltonian`、`nonHamiltonianDampingBreaksSymplectic` | **保留独立 Rank-1 物理数学扩展**（规范辛形式、泊松括号与哈密顿流）。 |
| **B** | [`Dynamics.FieldNoether`](../../../formal/Dao/Analysis/Dynamics/FieldNoether.lean) | 1350 | 叶模块 | `STRUCTURES-AND-DYNAMICS-MAP.zh.md`、`WEN-CANON-ATLAS.zh.md`、`wen/atlas/laws.json`、anchor registry | `maxwellGaugeNoetherSecondIdentity`、`procaMassTermBreaksGaugeSymmetry` | **保留独立 Rank-1 物理数学扩展**（场论 Noether 定理与 Maxwell/Proca 规范对称破缺）。 |
| **C. 定量学习、资格迹、反馈与互惠动力学（6）** | [`Dynamics.EligibilitySNR`](../../../formal/Dao/Analysis/Dynamics/EligibilitySNR.lean) | 495 | 叶模块 | `docs/papers/learning-to-change/paper-zh.md`、`REDISCOVERING-CONCEPTS.zh.md`、`docs/README.md`、anchor registry | `forgettingCurvature`、`zeroJointExcessIff`、`parallelSumPareto` | **保留独立 Rank-1 定量模型**。依赖独立同方差微扰与线性资格迹实数假设；若硬包进秩 0 离散核心只会掩盖统计前提。 |
| **C** | [`Dynamics.RecentInput`](../../../formal/Dao/Analysis/Dynamics/RecentInput.lean) | 219 | 叶模块 | `docs/papers/learning-to-change/paper-zh.md`、atlas、anchor registry | `recentIff`、`decodableIff`、`decodableIffOfPos` | **保留独立 Rank-1 定量模型**（衰减和与扰动容限 `ε` 下恢复最近输入）。 |
| **C** | [`Dynamics.FeedbackWeight`](../../../formal/Dao/Analysis/Dynamics/FeedbackWeight.lean) | 176 | 被 `WalkFeedback` 导入 | `FIVE-QUESTIONS.zh.md`、`REASON-AND-SIGNALS.zh.md`、atlas、anchor registry | `necessary`、`tracksIff` | **保留独立 Rank-1 定量模型**（固定互权与外部报告累积权重跟踪充要条件；报告可用与准确为显式输入假设）。 |
| **C** | [`Dynamics.WalkFeedback`](../../../formal/Dao/Analysis/Dynamics/WalkFeedback.lean) | 91 | 导入 `FeedbackWeight` | `FIVE-QUESTIONS.zh.md`、`REASON-AND-SIGNALS.zh.md`、atlas | `adjacent`、`spaced` | **保留独立 Rank-1 定量模型**（`FeedbackWeight` 配套双访客触发实例）。 |
| **C** | [`Dynamics.PhaseResponse`](../../../formal/Dao/Analysis/Dynamics/PhaseResponse.lean) | 299 | 叶模块 | `INFORMATION-AND-TIME.zh.md`、`STRUCTURES-AND-DYNAMICS-MAP.zh.md`、atlas、anchor registry | `sameEnergyIff`、`linearReadings`、`noPowerDecoder` | **保留独立 Rank-1 定量模型**（无阻尼线性振子组对平方三音信号相位的结构性盲区）。 |
| **C** | [`Dynamics.ReciprocalResponse`](../../../formal/Dao/Analysis/Dynamics/ReciprocalResponse.lean) | 341 | 叶模块 | `formal/README.md`、`COOPERATION-AND-RENEWAL.zh.md`、`MIND-COMPLETENESS.zh.md`、atlas、anchor registry | `settles`、`cycleIffOrder`、`unstableIff` | **保留独立 Rank-1 定量模型**（有界双向阈值增益响应的终态分类，源自归档冲突动力学实数分支）。 |
| **D. 有限预算与延迟探针决策模型（3）** | [`Decision.DelayedQuestion`](../../../formal/Dao/Analysis/Decision/DelayedQuestion.lean) | 250 | 叶模块（仅导 `Mathlib.Data.Fintype.Prod`） | `docs/papers/nature-of-attention-and-compression/paper-{en,zh}.md`、`REDISCOVERING-CONCEPTS.zh.md`、`INQUIRY-BOUNDARY.zh.md`、`KEEPING-INQUIRY-OPEN.zh.md`、`KERNEL.{zh.,}md`、anchor registry | `noReadCapacity`、`timing`、`parityBlocked`、`noCoarsest` | **保留独立 Rank-1 决策模型**。虽为有限组合模型，其与 `ResidualReadout`/`WriteTrace`/`LearnedReading` 的概念交汇已在设计笔记写清，无需为刷连通数硬加 `Dao.Core` 包装壳。 |
| **D** | [`Decision.ReadBudget`](../../../formal/Dao/Analysis/Decision/ReadBudget.lean) | 135 | 叶模块 | `wen/atlas/glyphs/05_quant_learning_dynamics.json`、atlas、anchor registry | `turnRead`、`horizonRead`、`readAllOptimal` | **保留独立 Rank-1 决策模型**（有限库存擦除读数的实数 Bellman 递归）。 |
| **D** | [`Decision.TimelyReply`](../../../formal/Dao/Analysis/Decision/TimelyReply.lean) | 185 | 叶模块 | `UNCERTAINTY-AND-CONCERN.zh.md`、atlas、anchor registry | `scarce`、`frequent`、`noPrivateGain`、`matters` | **保留独立 Rank-1 决策模型**（截止期前单次二元回复到达概率界 `a, b` 的不等式分析）。 |

### 1.3 反「过家家」裁定与不借声望防火墙

1. **为什么严禁为了把 `17` 刷成 `0` 而强行接回 `Dao.Core.*`**：
   - **A 组（3 个 `Geometry` 模块）本就不是孤岛**：它们是被核心连通桥模块（`QuadraticToRebitBridge`、`MultiBodyChirality`、`CarrierReadout`）消费的**纯数学底层基底**。让基底反向导入 `Dao.Core` 会破坏单向分层。
   - **B/C/D 组（14 个连续物理、实数定量学习与 Bellman/延迟决策模块）与秩 0 核心的数学语境天然正交**：秩 0 `Dao.Core` 是无选择公理、纯 `Init` 的离散关系/不动点骨架，而 B/C/D 组建立在实数微积分、李代数、辛几何、三角函数或实值概率界之上。为了消除「孤岛数」而强行塞入无实质推导作用的 `import Dao.Core.*` 桥壳，是典型的**假连接与刷表过家家**（直接违背 `AGENTS.md` 求真底线）。
2. **三条不借声望防火墙（引用这些模块时必须遵守）**：
   - **公理与层级隔离**：全部 `17` 个模块均为 Rank-1 `extension`、Mathlib 标准三公理，严禁在文档、论文或汇报中将它们混同为 Rank-0 `#[]` 零公理或 `spine` 主干定理；
   - **前提显式边界**：引用 B/C/D 组定理到对齐或学习论证时，须就地写明其连续/统计/固定权重假设（如光滑拉格朗日、独立微扰、固定到达率 `a, b`），不得从物理守恒或实数 SNR 跃迁为一般对齐保证（`验 ⊭`、`独 ⊭`）；
   - **诚实演进机制**：只有当未来某条新证明**确实以非平凡方式**用到 `Dao.Core.*` 定义时，才自然建立导入边；届时 `check_architecture.py` 会自动报错提示将其移出 `standalone_analysis_modules`。

---

## 二、`full-release-verify` 服务器全量发布门禁逐项审计与收口

### 2.1 `.github/workflows/ci.yml` 七任务全景核查

当前 `.github/workflows/ci.yml` 的触发器为 `push`（`main`）、`pull_request` 与 `workflow_dispatch`，共含 **7 个 job**。当以 `workflow_dispatch` 触发整体发布验证时，前 6 个常规 job 与第 7 个 `full-release-verify`（带 `if: github.event_name == 'workflow_dispatch'`）**会同时触发**：

| Job | 触发时机 | 覆盖内容（已基于 `fd24d06b7c` 同步落入 `.github/workflows/ci.yml`） | 核查结论 |
|---|---|---|---|
| `formal-arch` | push / PR / dispatch | `check_architecture.py`、`sync_formal_docs.py --check`、`verify_sitop_wire_parity.py`（26/26）、`nanoda-receipts-v3/generate_receipts.py --check` | **正常**（`ProjectionAudit` 与 `GovExecWasmModule` 3 份契约已由 `check_architecture.py` 覆盖；`nanoda-v3` 为离线回执完整性校验）。 |
| `wen-native-general` | push / PR / dispatch | 7 个 live Native/Lock-A Rust crate 单测、编译 `daoli-wen-native-wasm`、`test_unified_workbench.mjs`、`test_cutover_verify_guards.py`、`cutover_verify.py --static-only` | **正常**。 |
| `wen-general-bridges-and-parity` | push / PR / dispatch | 定向 `lake build`（含 `DaoCore`、`VerdictWasmModule`、`GovExecWasmModule`）、61 条通用桥 `--require-fresh`、36 例 Xing 对齐、发射 `daoli_verified_{verdict,gov_exec}.wasm`、`verify_verified_gov_exec_wasm.py`、`cutover_verify.py --static-only --require-built-wasm` | **基本正常**（注：此处未跑 `verify_verified_verdict_wasm.py`，因未编译 Rust `daoli-verdict-wasm`；应由 `full-release-verify` 补齐 3-way 对齐）。 |
| `formal-core-isolated` | push / PR / dispatch | `(cd formal/core-isolated && lake build && lake test)`（无 Mathlib 编译 `DaoCore` [含 `ProjectionAudit`] + `DaoZeroAxiomDomains` [含 `GovExecWasmModule`] + 3 个客户端） | **正常**。 |
| `wen-wasm-and-cli` | push / PR / dispatch | 核对冻结 `daoli_kernel_wasm.wasm` SHA-256、兼容 crate 测试（含 `daoli-cgg --features diff-ref`）、编译 **9** 个零导入零浮点 WASM crate、`test_kernel_wasm`、`test_bootstrap_phase4b`、`copy_wasm.mjs`、`verify_wen_sitop`、`sitop_cli`（26+6）、5 套 Web IDE E2E、上传 `wen-web-dist` artifact | **正常**（`wen-web-dist` 包含全部 9 个 WASM + `wen-stage2`/`wen-kernel`/`wen-sitop` + `manifest.json`）。 |
| `mirror-and-docs` | push / PR / dispatch（`needs: wen-wasm-and-cli`） | `cargo test -p daoli-wen-m0` + `cargo build -p daoli-wen-m0 --bin wen_m0`、下载 `wen-web-dist`、验证 `daoli_seed_wasm` + `daoli_verdict_wasm`、跑 `mirror/tests`（含 `test_projection_audit.py`）、SM1/Phase-2、`verify-golden --wasm`（7/7）、`PATH=""` 零依赖回退 | **正常**（已落入基线 `fd24d06b7c`）。 |
| `full-release-verify` | **仅 `workflow_dispatch`** | 作为发布前单机全量总门禁（对齐 `AGENTS.md#verification` 发布表） | **原发现 2 项硬阻断缺陷 + 4 项覆盖缺口，现已基于 `fd24d06b7c` 同步应用 R1–R5 补丁落入 `.github/workflows/ci.yml`**（见下节）。 |

### 2.2 `full-release-verify` 逐步骤静态核查表与发现的缺口

对照 [`AGENTS.md#verification`](../../../AGENTS.md#verification) 的服务器全量清单与实机脚本源码逐行核对 `.github/workflows/ci.yml:282-321`：

| 编号 | 级别 | 检查项 / 对应步骤 | 现状与静态分析 | 修复要求 |
|---|---|---|---|---|
| **R1** | **硬阻断（必挂）** | `wen/web/dist/` 产物缺失（`needs` 与 WASM 构建缺失） | `git ls-files wen/web/dist` **仅跟踪 1 个文件**（`daoli_kernel_wasm.wasm`）。`full-release-verify` 未声明 `needs: wen-wasm-and-cli`、未下载 `wen-web-dist`，也未编译 9 个 WASM crate 或运行 `test_bootstrap_phase4b.mjs` / `copy_wasm.mjs`。因此在干净 `ubuntu-latest` 上：<br>① `run_wen4_all.mjs` 到 `seed-engine-7gates`（`--require-wasm`）必因缺 `daoli_seed_wasm.wasm` 崩溃，到 `unified-workbench` 必因缺 `daoli_wen_native_wasm.wasm` 崩溃；<br>② `cutover_verify.py` 到 `wen_sitop_bootstrap_and_abi`、`wen_sitop_cli_*`、5 套 Web IDE E2E、`mirror_unittest_suite`、`mirror_verify_golden_wasm` 必因缺 `wen-stage2.wasm`/`wen-sitop.wasm`/`daoli_verdict_wasm.wasm`/`daoli_cgg_wasm.wasm` 等全面崩溃。 | 为 `full-release-verify` 加上 `needs: wen-wasm-and-cli` 并 `actions/download-artifact@v4` 下载 `wen-web-dist` 至 `wen/web/dist`（零重复编译 9 个 WASM），并校验关键 `.wasm` 非空。 |
| **R2** | **高风险（顺序脆弱）** | `wen/target/debug/wen_m0` 二进制前置构建 | `run_wen4_all.mjs` 中的 `take-sharing` / `ticket-*` / `inquiry-opportunity` 以及 `cutover_verify.py` 中的 `mirror_unittest_suite` 依赖 `wen/target/debug/wen_m0`。目前仅隐式依赖 `run_wen4_all.mjs` 中段 `cargo test -p daoli-wen-m0` 附带编译，未像 `mirror-and-docs` 那样显式执行 `cargo build --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0`。 | 在运行 `run_wen4_all.mjs` 前显式构建 `wen_m0` 二进制。 |
| **R3** | **覆盖缺口** | Lean 发射 `daoli_verified_verdict.wasm` 的 3-way 逐位对齐 | `full-release-verify` L315–317 发射了 `daoli_verified_verdict.wasm` 与 `daoli_verified_gov_exec.wasm`，但**只跑了 `verify_verified_gov_exec_wasm.py`**，漏跑了 `wen/scripts/verify_verified_verdict_wasm.py`（Lean 编译 WASM ↔ Rust `daoli_verdict_wasm.wasm` ↔ Lean `VerdictKernel` 的 71+ 向量 3-way 逐位对齐）。 | 下载 `wen-web-dist` 后，在发射步骤紧接补跑 `python3 -B -O wen/scripts/verify_verified_verdict_wasm.py`。 |
| **R4** | **覆盖缺口** | `mirror verify-seed` 独有的 4 项发布核验未接入 CI | [`mirror/verify_seed.py`](../../../mirror/verify_seed.py) `--profile full` 中的 `q2_native_def_graph`（`audit_native_def_graph.py --check`）、`ex9_offline_replay`（`replay_ex9.py --check`）、`verdict_kernel_parity`、`governance_3way_parity` 均未在当前 7 个 job 中独立产出签名回执（前两项在全 CI 中完全未跑）。 | 补一步 `python3 -B -O -m mirror verify-seed --only q2_native_def_graph,ex9_offline_replay,verdict_kernel_parity,governance_3way_parity`（轻量补齐且产出 SHA-256 签名种子回执，避免重复重跑 `core-isolated` 与 `mirror_tests`；注：`verdict_kernel_parity` 在 `.olean` 与 `daoli_verified_verdict.wasm` 存在时会复跑一次 `verify_verified_verdict_wasm.py`，与 R3 的轻度重叠系有意保留，以便 R3 紧邻 emit 步骤即时定位回归）。 |
| **R5** | **覆盖缺口** | `DaoTools`（`Dao.Tools.PhiExport`）不在 `formal/lakefile.toml` `defaultTargets` 中 | `./lakew build` 仅构建 `DaoCore`、`DaoAnalysis`、`DaoLearning`、`DaoAlignment`；`./lakew test` 会经 `Dao.Test.Axioms` 一并构建 12 个 `DaoQuarantined` 模块和 `Dao.Test.*`，但 **`DaoTools` 从未被编译验证**。 | 在 `Full Lean build and test suite` 步增加 `./lakew build DaoTools`。 |
| **R6** | **次要提示** | `daoli_kernel_v2_wasm.wasm` 仅在存在时被 `test_wen4_workbench.mjs` 实测 | `run_wen4_all.mjs` 跑了 `daoli-kernel-v2-wasm` 的宿主 Cargo 单测，但未编 `wasm32-unknown-unknown` 目标，故 `test_wen4_workbench.mjs:1344-1350` 会跳过实时 v2 WASM 合同检查（非阻断）。 | 记作已知选配项；若发布涉及 `daoli-kernel-v2-wasm` 改动再纳入构建。 |
| **R7** | **已对齐项核实** | 30 古典 + 61 通用桥、36 Xing 向量、`ProjectionAudit`、`GovExecWasmModule` | ① `run_wen4_all.mjs` 与 `cutover_verify.py --with-lean --with-cargo` 均核验 30 古典桥 + 61 通用桥（`--require-fresh`）与 36 例 Xing 对齐；<br>② `Dao.Core.Communication.ProjectionAudit` 在 `Dao.Core.+` 内，由 `./lakew build`、`./lakew test`（零公理审计）和 `formal-core-isolated` 覆盖，`mirror/projection_audit.py` 由 `mirror/tests/test_projection_audit.py` 覆盖；<br>③ `GovExecWasmModule` 3 份声明契约由 `./lakew test` 覆盖，4-way 逐位对齐由 `verify_verified_gov_exec_wasm.py` 覆盖，manifest/SHA-256 由 `--require-built-wasm` 覆盖。 | **无需改动，已全覆盖**。 |
| **R8** | **诚实边界** | `nanoda-v3` 第二核覆盖范围与服务器行为 | `formal-arch` 与 `cutover_verify.py` 均运行 `empirical/mirror/nanoda-receipts-v3/generate_receipts.py --check`（非空洞门禁，当前 **`88` 模块已验且与现树一致，`116` 未覆盖**）。GitHub Actions `ubuntu-latest` 未安装 `lean4export` 与 `nanoda_bin`，因此 CI 只核对**已提交回执与当前源码/工具链的哈希绑定**，不在线重跑 `nanoda_bin`。 | 保持诚实口径，不宣称 CI 覆盖全库实时第二核；扩大 `nanoda-v3` 覆盖需在具 `lean4export` + `nanoda_bin` 的主机运行生成器并提交回执与 `formal/INDEX.md`。 |

### 2.3 已基于 `fd24d06b7c` 同步落入 `.github/workflows/ci.yml` 的 R1–R5 补丁

> **落地说明**：本收口补丁已基于 `fd24d06b7c` 同步落入 `.github/workflows/ci.yml` 的 `full-release-verify`（原 L282–321），一次修齐 **R1–R5**（保留 `fd24d06b7c` 前序全部去重与 `--profile` 改动；R3 与 R4 `verdict_kernel_parity` 的轻度重叠系有意保留，以便紧邻 emit 步骤即时定位）：

```diff
   full-release-verify:
     name: Full Server Release Suite (workflow_dispatch only)
+    needs: wen-wasm-and-cli
     if: github.event_name == 'workflow_dispatch'
     runs-on: ubuntu-latest
     timeout-minutes: 120
@@ -302,19 +303,35 @@ jobs:
       - name: Install elan (toolchain from formal/lean-toolchain)
         run: |
           curl -sSfL https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh | sh -s -- -y --default-toolchain none
           echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
+      - name: Download built wen/web/dist bundle (9 WASM crates + wen-stage2/wen-sitop)
+        uses: actions/download-artifact@v4
+        with:
+          name: wen-web-dist
+          path: wen/web/dist
+      - name: Verify required WASM bundle & build wen_m0 binary
+        run: |
+          test -s wen/web/dist/daoli_seed_wasm.wasm
+          test -s wen/web/dist/daoli_verdict_wasm.wasm
+          test -s wen/web/dist/daoli_wen_native_wasm.wasm
+          test -s wen/web/dist/wen-stage2.wasm
+          test -s wen/web/dist/wen-sitop.wasm
+          cargo build --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0
       - name: Full Lean build and test suite
         working-directory: formal
         run: |
           lake exe cache get || true
           ./lakew build
+          ./lakew build DaoTools
           ./lakew test
-      - name: Emit Lean-compiled WASM binaries for release verification
+      - name: Emit & verify Lean-compiled WASM binaries (Verdict 3-way + GovExec 4-way)
         run: |
           python3 -B -O wen/scripts/emit_verified_verdict_wasm.py --out wen/web/dist/daoli_verified_verdict.wasm
+          python3 -B -O wen/scripts/verify_verified_verdict_wasm.py
           python3 -B -O wen/scripts/emit_verified_gov_exec_wasm.py --out wen/web/dist/daoli_verified_gov_exec.wasm
           python3 -B -O wen/scripts/verify_verified_gov_exec_wasm.py
       - name: Run full Wen4 verification suite
         run: node --no-maglev wen/tests/run_wen4_all.mjs
+      - name: Run remaining verify-seed release checks (Q2 def-graph, EX9, parity)
+        run: python3 -B -O -m mirror verify-seed --only q2_native_def_graph,ex9_offline_replay,verdict_kernel_parity,governance_3way_parity
       - name: Run full cutover verification with Lean and Cargo
         run: python3 -B -O wen/scripts/cutover_verify.py --with-lean --with-cargo --require-built-wasm
```

### 2.4 何时触发服务器全量发布门禁的操作准则

1. **日常改动 / 单线修复 / 多线汇合（本机 Mac）**：
   - 严禁在本机跑 `./lakew build && ./lakew test`、完整 `run_wen4_all.mjs` 或 `cutover_verify.py --with-lean --with-cargo`；
   - 只跑所改模块的聚焦编译/单测 + 合入 `main` 前跑一次轻量静态门禁 `python3 -B -O wen/scripts/cutover_verify.py --static-only`；
   - 汇报时如实注明“已跑聚焦检查与 `--static-only`，全量套件未在本机运行，留待发布前在服务器触发”。
2. **整体发布前（服务器 `workflow_dispatch`，必须经 Ren 授权 `git push`）**：
   - 先确认上述 `ci.yml` 补丁已合入 `main`，且本机 `cutover_verify.py --static-only` 全绿；
   - 经 Ren 明确授权后推送目标发布提交至远端，在 GitHub Actions 对 `Seeing the Way v1.0 CI` 手动触发一次 **`workflow_dispatch`**（一次运行自动涵盖全部 6 个常规 job + `full-release-verify`）；
   - 如个别项失败：修复后本地只跑聚焦复验，再由 Ren 授权推送或仅重跑失败的服务器 job，不在本机重跑全量。
3. **本机独立第二核更新（可选，独立于 GitHub Actions）**：
   - 仅当严格零公理层出现关键新增模块且需要扩展 `nanoda-v3` 覆盖时，在安装有 `lean4export` 与 `nanoda_bin` 的环境运行 `empirical/mirror/nanoda-receipts-v3/generate_receipts.py` 增量补签，并同步运行 `python3 -B formal/scripts/sync_formal_docs.py --write` 更新 `formal/INDEX.md`。
