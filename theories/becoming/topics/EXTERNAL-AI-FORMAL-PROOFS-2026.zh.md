# 2026 外部 AI 形式化证明汇编与结构对表（`AFP1`）

[首页](../../../README.zh.md) · [English](EXTERNAL-AI-FORMAL-PROOFS-2026.md) · [溯源与 Palomar 协议](PROVENANCE-AND-PALOMAR-PROTOCOL.md) · [形式内核](../KERNEL.zh.md) · [经纬活镜](../LIVING-LENSES.zh.md) · [复杂度边界宪章](COMPLEXITY-BOUNDARY-CHARTER.md) · [术语总表](../../../TERMINOLOGY.md) · [试错总账](../../../TESTS.md)

*2026 年 12 月 9 日（看板行 `AFP1`）。依据 2026 年 12 月 9 日 `AFP1` 蜂群指令（[来源记录](../../../sources/15-codex-theory-conversations/2026-12-09-afp1-external-ai-formal-proofs-ingestion.md)）及 `@dynamics-harvester`（`#11`）、`@complexity-harvester`（`#12`）、`@palomar-engineer`（`#13`）的核验交付撰写。下文严格标明认识论地位：`理 ⊢`（本地 `0`-公理 Lean 定理）、`用 ▷`（实证/运行接触）、`验 ⊭`（模型–世界边界）、`独 ⊭`（律义不推边界）、`公 ⇄`（公共对照桥面）、`unmapped_yet`（尚未形式映射），以及 **`external_machine_checked_pending_human_peer_review`**（外部机器核验但尚待人工同行审阅）。*

---

## 1. 认识论契约与边界（`验 ⊭` · `独 ⊭` · `公 ⇄`）

引入 2026 年外部 AI 形式化证明仓库必须严格守住三条底线：

1. **外部机器核验不等于人工同行审阅或现实认证（`external_machine_checked_pending_human_peer_review` + `验 ⊭`）：** Lean 编译通过仅保证在所声明公理与形式定义下通过类型检查，并不保证形式陈述忠实对应非形式论文命题，也不证明现实系统满足其前提（`AGENTS.md` 原则 2）。同时需如实记明：本次采编未对外部仓库重跑本地 `lake build` 或 `nanoda`（`openai/math` 的 `ComparatorChallenges/*.json` 均设 `"enable_nanoda": false` 并允许 `["propext", "Quot.sound", "Classical.choice"]`）。
2. **严禁偷渡规范结论（`独 ⊭`）：** 动力学、统计物理、复杂度与量子定理永不蕴含价值或规范立向（`ParamIndep.cannot_entail`，[`THEWAY.md`](../../../THEWAY.md)）。
3. **坚持范围落差披露与 `unmapped_yet` 诚实标记：** 凡 Lean 形式化目标窄于论文总标题之处（逐族列明），以及外部定理与本仓库四母柱（`P1–P4`）之间尚未建立 Lean 适配器之处，一律标为 `unmapped_yet`（`公 ⇄`），绝不冒充 `理 ⊢`。

---

## 2. 采编仓库与溯源矩阵

| 采编目录 | 上游仓库 | 固定 Commit SHA | 许可协议 | 摘要与覆盖范围 | 认识论地位 |
|---|---|---|---|---|---|
| [`openai-math-dynamics/`](../../../sources/ai-formal-proofs-2026/openai-math-dynamics/ANALYSIS.md) | `https://github.com/openai/math` | `231fff3d84657fd4e36282e32c099d048bbe6b68`（`2026-12-05T01:03:54Z`） | `Apache-2.0`（`LICENSE`） | [`PROVENANCE.json`](../../../sources/ai-formal-proofs-2026/openai-math-dynamics/PROVENANCE.json)：`48` 个 SHA-256 核验文本文件（第 `149`、`152`、`363`、`222`、`140` 族；零 PDF） | `external_machine_checked_pending_human_peer_review` |
| [`complexity-and-quantum/`](../../../sources/ai-formal-proofs-2026/complexity-and-quantum/ANALYSIS.md) | `https://github.com/anthropics/formal-math` 与 `https://github.com/openai/math` | `6bb031d7ecd6f25331359cd20e5d4333f389da9b`（Anthropic）· `231fff3d84657fd4e36282e32c099d048bbe6b68`（OpenAI） | `Apache-2.0`（`LICENSE-anthropic`、`LICENSE-openai`） | [`PROVENANCE.json`](../../../sources/ai-formal-proofs-2026/complexity-and-quantum/PROVENANCE.json)：`42` 个 SHA-256 核验文本文件（`anthropic-vp-vnp/`、`anthropic-eth/`、`anthropic-isp/`、`openai-274-qac0/`、`openai-272-secret-key/`、`openai-298-free-entropy/`） | `external_machine_checked_pending_human_peer_review` |
| [`palomar-and-ym-methodology/`](../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/ANALYSIS.md) | `PalomarRegistry/PalomarTemplate`、`anthropics/formal-math`、`scottnarmstrong/yang-mills-informalization` | `2891de4c48955af824969a263d31b25e7a9a1406`（Palomar）· `6bb031d7ecd6f25331359cd20e5d4333f389da9b`（Anthropic）· `86d5be312abafa24eef6d92c90ed0e7599a17c0c`（YM，分析 `OpenAI-YM-20261028` @ `3456e5e75cf8d4cd558955a5c7638fba2d68f464`） | `Apache-2.0`（`LICENSE-palomar`、`LICENSE-anthropic`、`LICENSE-ym`） | [`PROVENANCE.json`](../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/PROVENANCE.json)：`14` 个 SHA-256 核验文件（`palomar-template/`、`anthropic-formal-math/comparator-check.sh`、`yang-mills-informalization/`） | `external_machine_checked_pending_human_peer_review` |
| [`becoming-palomar-facade/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/README.md) | 本地 `Becoming` 核（改编自 `PalomarTemplate`） | `antigravity/afp1-converged-20261209` | `Apache-2.0`（署明源自 `PalomarTemplate`） | `leanprover/lean4:v4.30.0-rc2`，纯 `Init`，`permitted_axioms: []`，`14` 条 `BecomingPalomar.*` 定理，收据 `f141437b` | **`理 ⊢`（`0` 公理，`#print axioms` = `[]`）** |

---

## 3. 开放动力学与统计物理（`openai/math`，`@dynamics-harvester`）

详细技术剖析见 [`openai-math-dynamics/ANALYSIS.md`](../../../sources/ai-formal-proofs-2026/openai-math-dynamics/ANALYSIS.md)。以下五族均依赖 `Mathlib`（`propext`、`Quot.sound`、`Classical.choice`）且设 `"enable_nanoda": false`，认识论地位均为 `external_machine_checked_pending_human_peer_review`：

| 编号 | 精确 Lean 定理名 | Lean 覆盖范围 vs. 预印本落差 | 与本仓库母柱/概念挂钩（`公 ⇄` / `unmapped_yet`） |
|---|---|---|---|
| **149**（`MassAction`） | `OAI.Problem326.global_bounded_persistent_solution`、`OAI.Problem326.compact_convex_invariant_polytope` | **Lean 已证：** 有限弱可逆质量作用系统下依赖初态的紧凸前向不变多面体 `K ⊆ PositiveState`（`ε ≤ x t i ≤ ε⁻¹`）。**仅见 10 月 5 日预印本：** 按化学计量兼容类一致成立的一致持久吸收集 `K_P`。 | **`P2` `Viability` 与 `DissipativeOpen`：** 在无界化学计量类上由循环反应回流构造 `Viability.Certificate`（`x0 ∈ K ⊆ PositiveState`）的具体 `Mathlib` 见证（对应 `cyclic_pair_dissipative_invariant`；形式桥接器属 `unmapped_yet`）。 |
| **152**（`SmoothObstruction`） | `OAI.SmoothObstruction.main`（`¬ HasSmoothPositiveVolumeModel μ T`） | **Lean 已证：** 存在 `StandardNonatomic`、`Ergodic`、`FiniteKSEntropy` 系统，对任意有限维紧致光滑（`C^∞`）保正密度流形（`𝓡 d` 与 `𝓡∂ d`）均不存在同构（含零测集）共轭。**仅见预印本：** 更强的零 KS 熵 `h_μ(T) = 0`。 | **`P1`（`FiberSplit`）与 `P4`（维度提升）：** 匹配粗粒度数值不变量（有限/零 KS 熵）永不保证有限维光滑流形可实现性（`SmoothSwitching` 阻障；概念呼应转移粘合裂隙，形式适配器 `unmapped_yet`）。 |
| **363**（`BoltzmannNonuniqueness`） | `OAI.BoltzmannNonuniqueness.nonuniqueness`（`¬ (F t =ᵐ[volume] G t)`） | **Lean 已证：** 从同一有界速度初值出发的两条截然不同 `AdmissibleGlobal` + `StrongEarly` 3D 周期硬球 Boltzmann 解，均满足局部质量守恒、总动量守恒与全局能量/熵耗散不等式。**仅见 10 月 5 日预印本：** 精确局部动量与局部能量守恒。 | **`P1` / `P2`（`DissipativeOpen` ≠ 轨迹唯一性）：** 全局相对熵耗散（`H`-定理不等式）与质量动量守恒只约束容许性（`Guard`），并不唯一决定非线性 PDE 演化轨迹（`验 ⊭`）。 |
| **222**（`IsingFiniteness`、`PerceptronFreeEnergy`、`SphericalField`） | `OAI.IsingPerceptron.variationalValue_real_of_continuous`、`OAI.SphericalPerceptronFreeEnergy.main`、`OAI.SphericalPerceptron.spherical_linear_field_formula` | **Lean 已证：** Ising 变分有界性；球面感知机极限自由能密度（期望与依概率收敛至 `variationalValue = p`）；球面线性场对偶公式。**仅见预印本：** 负边缘 `-1` 处的微观阻塞（jamming）指数 `(γ, θ)`。 | **`WM9` `GrokkingScaling`（`P2`/`P3`）：** 对应 `GrokkingScaling` 有限维容量墙（`welch_k_sparse_capacity_wall`）的热力学 `N → ∞, M = ⌊α N⌋₊` 连续极限；阻塞 RSB 指数仍属未形式化（`unmapped_yet`）。 |
| **140**（`NoiselessRegression` 及 7 配套模块） | `OAI.NoiselessRegression.main`（`SubquadraticMemory ∧ FixedQuadraticMemory`）、`OAI.MemoryPrecision.main`、`OAI.PosteriorReplicas.source_main`、`OAI.RepeatedLocalization.FiniteEntropy.finite_expected_regularization`、`OAI.RepeatedLocalization.repeated_localization`、`OAI.AllScaleInverseVolume.inverse_volume_without_support`、`OAI.KernelPotential.{kernel_coercivity,actual_row_drift}`、`OAI.ProjectionMoments.main`、`OAI.CurrentProjection.{mixedMomentMain..fiberBlockMain}`、`OAI.SubsphereCurrent.full_current_main_scope` | **Lean 已证：** 当持久记忆比特数 `M ≤ A d²` 或 `o(d²)` 时，无噪声高斯线性回归以 `2/3` 成功率恢复需样本 `T ≥ c_A d log(1/ε)`（`d ≥ 32`）；`140.md` 注明 `3/5` 阈值与 `d = 2` 辅助归约不在所选挑战内。 | **`P1`（`FinitePrefixFirewall`、`FiberSplit`）+ `P2`（`DissipativeOpen`）+ `WM9`：** 有限记忆盲区的高维连续定量推广：`actual_row_drift`（`averagePhi (outgoingLaw μ rule) ≤ averagePhi μ + C d`）与 `DiscreteDissipative` 存量–供给界同构（`OrderedScale` 适配器 `unmapped_yet`）。 |

---

## 4. 复杂度与量子形式化证明（`anthropics/formal-math` 与 `openai/math`，`@complexity-harvester`）

详细技术剖析见 [`complexity-and-quantum/ANALYSIS.md`](../../../sources/ai-formal-proofs-2026/complexity-and-quantum/ANALYSIS.md)，并严格对照 [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md) 审查：

| 外部文件簇 | 精确 Lean 锚点 | 证明机制 | 与宪章/本地内核对应 | 严格不蕴含边界（`⊭`） |
|---|---|---|---|---|
| `anthropic-vp-vnp/` | `Solution.mainTheorem`、`Solution.mainTheoremApprox`、`Solution.separation`（`VP ⊂ VNP`）、`Solution.separationClosure`（`¬ VNP ⊆ VPBar`）、`Solution.permanent_over_real` | `MvPolynomial V F` 与 `LaurentSeries F` 上算术电路门数下界 `s > m^{c (log₂ m)^{1/3}}`，`hc` 覆盖全特征 `p`，`perm` 限 `p ≠ 2` | **六墙滤网第 4 墙**（代数化与抵消）与 **第 2 墙**（`p ≠ 2` 避开特征 2 下 `perm = det` 塌缩） | **`VP ≠ VNP ⊭ P ≠ NP`**（多项式环门计数不包含布尔图灵机比特模型或催化空间/叶凸性桥接） |
| `anthropic-eth/` | `MainResults.ethIsFalse`（`s 3 = 0`）、`MainResults.mainTheorem`（`Turing.FinTM2` 上 `≤ ⌊2^{C · min{k m/√(log₂ m), k² n log₂ log₂ n/√(log₂ n)}}⌋₊` 步） | `K_K` 图上张量网络秩缩并（`SWAP = I - 2·singlet`，秩积 `≤ 12^λ`）并编译到 `TM2ComputableAux Bool Bool` | **宪章 §3** 具体 `Turing.FinTM2` 替代路径（绕开未完 `TM2ComputableInPolyTime.comp`）+ **`P3`** 张量秩切粘合 | 纯渐近上界（多项式开销吸收进 `C`）；**`¬ ETH ⊭ P = NP`**、**`¬ ETH ⊭ P ≠ NP`**、**`验 ⊭`** |
| `anthropic-isp/` | `Solution.onL2`（`OnL2`）、`Solution.not_ISP`（`¬ ISP`）、`Solution.hilbert_space_form`（`HilbertSpaceForm`）于 `ℓ²(ℕ, ℂ)` | 嵌套有限空间 `K_0 ⊂ K_1 ⊂ ⋯` 上幂零循环扰动的强极限收缩算子 `T`，另附 `DEVIATIONS.md` | **`P1` 逆闭合**（越出 [`QuantumOperatorLayer`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean) 有限 `[Fintype]` 原则 2 边界；对接 [`OperationalSpace.InfiniteDim`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/InfiniteDim.lean)） | 有限维希尔伯特空间恒有不变子空间（`¬ FiniteDimensional ℂ H` 不可省）；非 II/III 型因子定理 |
| `openai-274-qac0/` | `OAI.QAC.parity_lower_bound`、`OAI.QAC.parity_lower_bound_polynomial_size`（`< 2/3`） | `inputHadamard` 共轭 + `OAI.InformationTheory.QuantumCircuit.Localization`（`‖(H(W† P₀ W)H)(flip(x), x)‖ ≤ exp(-N^s)`） | 与 [`FaultTolerantShallowQuantum`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/fault-tolerant-shallow-quantum/FaultTolerantShallowQuantum.lean)（`BGK3`：深 6 胜过 `NC⁰` 空间关系）及 [`ParityOrderReduction`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/ParityOrderReduction.lean) 形成精确互补 | 仅限常数深度 `d` 的 `QAC⁰`（`layers.length ≤ d`）；**`Parity ∉ QAC⁰ ⊭ P ≠ BQP`** 且 **`⊭ P ≠ NP`**；正则轨剪枝不在 Comparator 范围内（`274.md`） |
| `openai-272-secret-key/` | `OAI.DimensionTen.main_pair`（10 维 `PPT` 对满足 `¬ EntanglementBreaking (phiTwo ∘ phiOne)`）、`OAI.DimensionTen.exists_channel_fin21`（21 维 TP-PPT `Θ` 满足 `¬ EntanglementBreaking (Θ.comp Θ)`） | `Mat 4` 上整数 `blocksZ` 铅笔提升至 `ℂ¹⁰`/`ℂ⁶`，Veronese 配对强制 Choi 值域无非零乘积向量 | **`P3` 复合非闭合：** 证明 `PPT` 锥在两步复合下不闭合，直接落入 `QuantumOperatorLayer` 与 [`OperationalSpace.Classicality`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Classicality.lean) | 伴随论文的“零可蒸馏密钥”命题明确位于两条 Comparator 陈述之外（`272.md`） |
| `openai-298-free-entropy/` | `OAI.FiniteEntropySeparation.main`（`(⊥ : EReal) < chi τ X ≤ chiStar τ X S - 1/2 < ⊤`） | 迹冯·诺依曼代数 `VonNeumannAlgebra H` 中有界自伴元组 `X` 与自由半圆噪声 `FreeStandardNoise τ X S` 下 `chi` 与 `chiStar` 严格分离 | **`P1` 有限矩阵微状态截断盲区**，界定超越 `QuantumOperatorLayer` 有限维 `[Fintype]` 边界的无限维现象 | 特定的 `chosenP + 1` 维构造元组；一般情形下有限矩阵微状态不可证 `χ = χ*`（`验 ⊭` 截断落差） |

---

## 5. Palomar 方法论与本地 `Becoming` Palomar 门面（`@palomar-engineer`）

详细方法论剖析见 [`palomar-and-ym-methodology/ANALYSIS.md`](../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/ANALYSIS.md) 与 [`PROVENANCE-AND-PALOMAR-PROTOCOL.md`](PROVENANCE-AND-PALOMAR-PROTOCOL.md)。

1. **可复用方法论（`PalomarTemplate`、`comparator-check.sh`、`yang-mills-informalization`）：**
   - **可审计声明面：** `Challenge.lean`（上限 `1,000` 行、`100 KiB`）绝不导入 `Solution.lean`；`comparator-check.sh` 强制 `"enable_nanoda": true` 并于 `landrun` 沙箱中执行 Lean 内核与独立 Rust 内核 `nanoda_bin` 双核重放，验证 `Challenge` 与 `Solution` 声明定义等价。
   - **五层非形式化与 `.olean` 抽取：** `yang-mills-informalization` 证明源码正则解析在 226 万引用中产生了约 57,000 处错判与 136 万漏判，必须基于**已编译 `.olean` 的支配树（dominator tree）**抽取依赖；其 `PROCESS.md` 针对 LLM 写稿五大失真模式制定“冻结主干句对映 + 隔离写手 + 盲审上下文”硬约束，`provenance.md` 建立机理级五分账本（`STANDARD`、`ADAPTED-BALABAN`、`ADAPTED-NLSM`、`ADAPTED-OTHER`、`candidate-NEW`），而 `anthropic-isp/DEVIATIONS.md` 提供了形式与论文差异逐条披露样板。
2. **本地 `0`-公理 `Becoming` Palomar 门面（[`becoming-palomar-facade/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/README.md)，`理 ⊢`）：**
   - 锁定 **`leanprover/lean4:v4.30.0-rc2`**、**纯 `Init`**（零 Mathlib）、`permitted_axioms: []`、`enable_nanoda: true`、零重复定义、零 `MARKET_WORDS`，按 `Apache-2.0` 署明源自 `PalomarRegistry/PalomarTemplate`。
   - `Challenge.lean.template`（121 行）与 `BecomingPalomarFacade.lean`（141 行）导出 **14 条 `BecomingPalomar.*` 定理**，已通过统一工作区校验 `check_becoming_palomar_facade.py --with-tampers`（`lean v4.30.0-rc2 -DwarningAsError=true`、`5/5` 篡改负控全拒、全部 14 次 `#print axioms` = `[]`，收据 `becoming-palomar-facade-verification.json` SHA-256 `f141437b...`）：
     - **`P1`：** `p1_fiberSplit_refutes_closed_cert`、`p1_fiberSplit_map_coarsen`、`p1_exactSummary_iff_fibers`
     - **`P2`：** `p2_gfp_step_viability`、`p2_cyclic_scale_pair_dissipative_invariant`、`p2_absorbing_radius_transfer`
     - **`P3`：** `p3_total_refutes_crossed_relations`、`p3_monotone_scalar_collapse`
     - **`P4`：** `p4_gap_unsaid`、`p4_unfolds_never_returns`
     - **`验 ⊭` 与 `独 ⊭`：** `firewall_verify_sound_prefix_monitor_passes_bad`、`firewall_verify_agree_refutes_exact_classifier`、`firewall_param_indep_cannot_entail`、`firewall_param_indep_cannot_entail_dep`。

---

## 6. 二维认识论骨架中的落位

| 认识论域 | `AFP1` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢`（本地 `0`-公理核）** | `becoming-palomar-facade/` 直接基于 `Becoming.*` 证成四母柱（`P1–P4`）与双不推边界的 `14` 条 `BecomingPalomar.*` 定理（`#print axioms = []`）。 | [`becoming-palomar-facade/`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/README.md)、[`Challenge.lean.template`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/Challenge.lean.template)、[`BecomingPalomarFacade.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-palomar-facade/BecomingPalomarFacade.lean) |
| **外部机器核验（`external_machine_checked_pending_human_peer_review`）** | 原样采编并带固定 commit SHA、`Apache-2.0` 许可与 SHA-256 `PROVENANCE.json` 的外部文本文件（`48` 动力学 + `42` 复杂度/量子 + `14` 方法论文件）。 | [`openai-math-dynamics/`](../../../sources/ai-formal-proofs-2026/openai-math-dynamics/ANALYSIS.md)、[`complexity-and-quantum/`](../../../sources/ai-formal-proofs-2026/complexity-and-quantum/ANALYSIS.md)、[`palomar-and-ym-methodology/`](../../../sources/ai-formal-proofs-2026/palomar-and-ym-methodology/ANALYSIS.md) |
| **`验 ⊭`（模型–世界边界）** | 内核类型检查永不认证现实前提成立或自然语言无歧义对齐；`openai/math` `"enable_nanoda": false` 与 Lean–预印本落差（`149`、`152`、`363`、`222`、`272`、`274`）均显式标明。 | [`COMPLEXITY-BOUNDARY-CHARTER.md`](COMPLEXITY-BOUNDARY-CHARTER.md)、[`PROVENANCE-AND-PALOMAR-PROTOCOL.md`](PROVENANCE-AND-PALOMAR-PROTOCOL.md) |
| **`独 ⊭`（律义不推边界）** | 通过 `firewall_param_indep_cannot_entail`、`firewall_param_indep_cannot_entail_dep` 与对外部定理的零规范推论保持严格隔离。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄` 与 `unmapped_yet`** | 外部定理与 `P1–P4`、六墙滤网、`QuantumOperatorLayer`、`OperationalSpace`、`GrokkingScaling` 的逐项对表；尚未形式化适配器（`149`→`Viability`、`140`→`OrderedScale`、`222` 阻塞指数）记为 `unmapped_yet`。 | [`PROVENANCE-AND-PALOMAR-PROTOCOL.md`](PROVENANCE-AND-PALOMAR-PROTOCOL.md) |
