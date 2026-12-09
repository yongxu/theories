# 连续随机成核、Volterra 开放载体、无坐标谱毯涌现与第一性原理闭合（`Item12ScopePhaseBoundary`，看板行 `IT12G` 与 `IT12H`）

[首页](../../../README.zh.md) · [English](CONTINUOUS-NUCLEATION-VOLTERRA-AND-SPECTRAL-EMERGENCE.md) · [Item 12 与 Crux 总汇](ITEM12-AND-CRUX-SYNTHESIS.zh.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [敞镜 Open Mirror](../../../tools/non_sovereign_mirror/README.md) · [试界场实验](../../../experiments/continuous-nucleation-volterra-emergence-lab/RESULTS.md)

*2026 年 12 月 9 日（`Row IT12G`，`order: 373`；由 `Row IT12H`，`order: 384` 接续扩展，`+0` 净新增 Lean 包）。在 [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) 内先净增 3 个 `IT12G` `L2` Mathlib 子模块（`ContinuousStochasticNucleation`、`ContinuousVolterraOpenCarriers`、`CoordinateFreeSpectralBlanket`——`165` 条内核定理 / `285` 项声明，`IT12G` 阶段全包 `392` 定理 / `988` 声明，[验凭](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/item12-scope-phase-boundary-verification.json) SHA-256 `8b6b7e888ad2a30faac54b530ed42d858535fdb556f8452e9cf5f36c1c5d1b64`），再净增 4 个 `IT12H` 第一性原理 `L2` Mathlib 子模块（`MicroscopicMarkovNucleation`、`CheegerAndPlasticityBifurcation`、`ContinuousTimeVolterraAndBranching`、`FirstPrinciplesToKernelBridge`——静态扫描新增 `+217` 条作者定理 / `+319` 项声明，全包达 `530` 条静态定理 / `890` 项静态声明，覆盖 `3 L1` 零公理 + `13 L2` Mathlib + 根模块，`IT12H` Heavy Solo Lean 核验待跑），并配套纯标准库预注册证伪实验 [`experiments/continuous-nucleation-volterra-emergence-lab/`](../../../experiments/continuous-nucleation-volterra-emergence-lab/RESULTS.md)（`FREEZE-SPEC.json` SHA-256 `b112e890af20c6f315bf1a0c6ed6f4005b9d3f037a5e3867418d20f5ea9827b2`，`6/6` 假设 `SUPPORTED`、`4/4` 朴素论断 `DEFEATED`、`6/6` 单元测试 `-B -O -W error` 通过）。*

*下文每条论断均严格标注认识论位置（`理 ⊢` Lean 4 机器已证、`用 ▷` 预注册试界场实测、`验 ⊭` 模型–世界边界、`独 ⊭` 律义边界、`向〔生〕 ∅_dyn` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改且绝不标量化。*

---

## 1. 总览：三大连续随机支柱 + Crux 三步可操作化（`公 ⇄`）

`IT12G` 在现有 [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) 内完成零净新增包（`+0`）的三模块 `L2` Mathlib 扩展，配套纯标准库预注册证伪试界场（[`experiments/continuous-nucleation-volterra-emergence-lab/`](../../../experiments/continuous-nucleation-volterra-emergence-lab/PROTOCOL.md)），并落定 `07 §4.7` The Crux 的三步可操作化路径：

1. **支柱一 — 空间随机成核 vs. 平均场锁死（`ContinuousStochasticNucleation.lean`，`L2` Mathlib，`50` 内核定理 / `32` 定义与类型 = `82` 声明）：** 形式化 `d` 维经典成核自由能（`cntFreeEnergy`、`critRadius_pos`、`barrierHeight_pos`）与 Freidlin–Wentzell Arrhenius 逃逸在双侧活噪声窗口 `ε_min < ε < ε_max` 内的相界（`living_noise_window_iff`），证明半透膜降张力打开活窗口（`membrane_tension_reduction_opens_living_window`），并与冻结锁死 `同`（`frozen_wall_tendsto_zero`）、过噪熔毁 `乱`（`chaos_wall_breaches_retention`）及无屏蔽平均场坍塌（`mean_field_unshielded_exposure_collapse_wall`）对比。
2. **支柱二 — 非马尔可夫 Volterra 记忆与开放载体分裂稀释（`ContinuousVolterraOpenCarriers.lean`，`L2` Mathlib，`50` 内核定理 / `64` 定义与类型 = `114` 声明）：** 区分指数核在精确最小安全窗口 `W*` 下的马尔可夫截断安全性（`minSafeWindow_iff_tailBound_le`、`expKernel_safe_truncation_restored`、`expKernel_window_strict_optimality`）与无界/重尾记忆下瞬时平衡始终成立却被历史回声击穿储备（`unbounded_kernel_matched_balance_collapse_wall`）及任意有限窗口监控失效（`nonMarkovian_truncation_fiberSplit`、`nonMarkovian_monitor_impossibility`）；同时形式化开放载体出生/分裂/合并的质量与 Volterra 平衡守恒（`splitCarrier_preserves_mass_and_volterra`、`mergeCarriers_preserves_mass_and_volterra`）及分裂稀释跌破下限坍塌（`iterated_split_dilution_floor_breach_wall`）。
3. **支柱三 — 无坐标连续非凸自组装（`CoordinateFreeSpectralBlanket.lean`，`L2` Mathlib，`EMP1` `E2`，`65` 内核定理 / `24` 定义与类型 = `89` 声明）：** 在无坐标对称耦合核 `W : V → V → ℝ` 上建立 `Equiv.Perm V` 群作用与严格置换不变电导率/可逆马尔可夫步漏出（`permuteKernel_mul`、`conductance_permute_invariant`、`obsB_markovStep_drift_le`、`indSet_leakage_eq_conductance`）、离散 Dirichlet 能量与体积正交中心模态 Rayleigh 界（`centeredMode_orthogonal`、`centeredMode_rayleigh_le_two_mul`），并对立于均匀混合扩展图不可形成低漏出边界之壁垒（`expander_no_low_conductance_cut`、`expander_centered_rayleigh_lower_bound`、`uniformKernel_isExpander`）。
4. **Crux 三步可操作化（`07 §4.7` → 工程与治理落点）：**
   - **第一步 — 通过共享基底与托管机制压缩“伪单向”外溢：** 凡存在真实物理、时空滞后或制度回流通道的“看似单向”外溢，通过共享基底或托管契约（escrow）显式闭环，将其拉入互惠内生视野（`reachesAlong` / `EndoRelevantAt` / 局域膜屏蔽）。
   - **第二步 — 在[`敞镜 Open Mirror`](../../../tools/non_sovereign_mirror/README.md) 中暴露 `unvoiced_parties` 以对抗 `foreseen_scope_rewards_willful_blindness`：** 鉴于 [`CruxAndInvarianceDissection.foreseen_scope_rewards_willful_blindness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary/CruxAndInvarianceDissection.lean) 已证“仅对已预见效应负责会奖励故意盲视”，[`敞镜`](../../../tools/non_sovereign_mirror/README.md)（`mirror_reflect` 的 `observations.unvoiced_parties`）在非主权前提下主动在 `缺` 通道呈明被排除发声的承受方。
   - **第三步 — 保持 [`THEWAY.md`](../../../THEWAY.md) 非标量化：** 将面对彻底单向/终代之外他者的立向（`向〔生〕 ∅_dyn`）严格留在动力学优化与标量代理目标之外（`独 ⊭`、`ParamIndep.cannot_entail`），防止 `VetoGuardedOrder` 或敞镜把规范敞开压扁为可优化指标。

---

## 2. 二维骨架中的落位

| 二维域 | `IT12G` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢`（形式化理论）** | 在 `Item12ScopePhaseBoundary` 内 `+0` 净新增包扩展 `3` 个 `IT12G` + `4` 个 `IT12H` `L2` Mathlib 子模块（`IT12G` `392` 内核定理 / `988` 声明，[验凭](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/item12-scope-phase-boundary-verification.json) SHA-256 `8b6b7e888ad2a30faac54b530ed42d858535fdb556f8452e9cf5f36c1c5d1b64`；`IT12H` 新增 `MicroscopicMarkovNucleation`、`CheegerAndPlasticityBifurcation`、`ContinuousTimeVolterraAndBranching`、`FirstPrinciplesToKernelBridge` 共 `+217` 静态定理 / `+319` 声明，全包 `530` 静态定理 / `890` 静态声明，Heavy Solo Lean 核验待跑）。 | [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) |
| **`用 ▷`（试界场实测）** | 预注册纯标准库确定性证伪实验（`N=40` 留出种子 `89101..89140`，`FREEZE-SPEC.json` SHA-256 `b112e890af20c6f315bf1a0c6ed6f4005b9d3f037a5e3867418d20f5ea9827b2`，`6/6` 假设 `SUPPORTED`、`4/4` 朴素论断 `DEFEATED`、`6/6` 单元测试通过）。 | [`PROTOCOL.md`](../../../experiments/continuous-nucleation-volterra-emergence-lab/PROTOCOL.md)、[`RESULTS.md`](../../../experiments/continuous-nucleation-volterra-emergence-lab/RESULTS.md) |
| **`验 ⊭`（模型–世界边界）** | 有限观测前缀与有限窗口马尔可夫监控永不能替现实系统签发永恒安全证书（`nucleation_finite_prefix_noncertification`、`volterra_finite_prefix_wall`、`spectral_blanket_finite_prefix_wall`、`NEVER_CERTIFIED_BY_FINITE_LOGS`）；经验落位仍属可错规则 2 辨认。 | [`check_item12_scope_phase_boundary.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/check_item12_scope_phase_boundary.py) |
| **`独 ⊭`（律义边界）** | 无论随机成核、Volterra 质量守恒还是谱边界自组装，均不逻辑蕴含对彻底单向他者的伦理立向（`nucleation_paramIndep_nonentailment`、`volterra_evaluative_nonentailment`、`spectral_blanket_evaluative_nonentailment`、`DYNAMICS_GUARDED_ORIENTATION_OPEN`）。 | [`ContinuousOneWayFirewall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary/ContinuousOneWayFirewall.lean) |
| **`向〔生〕 ∅_dyn`（开放立向）** | [`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改且非标量化（Crux 三步可操作化之第三步）。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 贯通连续随机多主体涌现（`IT12G`）与 Crux 三步可操作化（敞镜 `unvoiced_parties`、共享基底/托管压缩、非标量化 `THEWAY.md`）。 | 第 3–6 节 |

---

## 3. 支柱一 — 空间随机成核 vs. 平均场锁死（`ContinuousStochasticNucleation.lean`）

- **CNT 自由能与临界半径（`理 ⊢`）：** `F(R) = σ * R^(d-1) - Δf * R^d`（`d ≥ 2`、`σ > 0`、`Δf > 0`）具有正临界半径 `R* = ((d-1)/d)*(σ/Δf)`（`critRadius_pos`）、正势垒 `ΔF*`（`barrierHeight_pos`），在 `(0, R*)` 上严格递增（`cntFreeEnergy_deriv_pos_subcritical`、`cntFreeEnergy_strictMonoOn_subcritical`），在 `(R*, ∞)` 上严格递减（`cntFreeEnergy_deriv_neg_supercritical`、`cntFreeEnergy_strictAntiOn_supercritical`）。
- **双侧活噪声窗口（`ε_min < ε < ε_max`，`理 ⊢`）：** `living_noise_window_iff` 与 `living_noise_window_nonempty_iff` 刻画了成核逃逸越过 `p_nuc` 且保留率维持在 `1 - p_disrupt` 以上的精确噪声走廊。
- **三道成核失败墙（`理 ⊢`）：** 过冷冻结 `同` 墙（`frozen_wall_below_threshold`、`frozen_wall_tendsto_zero`、`frozen_wall_traps_subfloor`）；过噪熔毁 `乱` 墙（`chaos_wall_breaches_retention`）；无屏蔽平均场暴露坍塌墙（`mean_field_unshielded_exposure_collapse_wall`）。
- **半透膜降低张力（`理 ⊢`）：** `σ₂ < σ₁` 严格降低 `R*` 与 `ΔF*`（`membrane_tension_reduction_lowers_radius`、`membrane_tension_reduction_lowers_barrier`），抬高逃逸率（`membrane_tension_reduction_raises_escape`），并能为原本无解的裸高张力边界打开活噪声窗口（`membrane_tension_reduction_opens_living_window`）。
- **主见证与双边界（`理 ⊢`）：** `nucleation_phase_boundary_master`、`nucleation_concrete_3d_witness`、`nucleation_finite_prefix_noncertification`（`验 ⊭`）与 `nucleation_paramIndep_nonentailment`（`独 ⊭`）。

---

## 4. 支柱二 — 非马尔可夫 Volterra 记忆与动态开放载体（`ContinuousVolterraOpenCarriers.lean`）

- **表面平衡坍塌与有限窗口 `FiberSplit`（`理 ⊢`）：** 即使每一步满足瞬时平衡 `d k ≤ s k` 使 `apparentReserve ≥ floor`（`apparentReserve_ge_of_instBalance`），累积 Volterra 回声仍可击穿真实储备（`apparent_balance_collapse_of_echo_exceeds`、`unbounded_kernel_matched_balance_collapse_wall`），且对任何有限截断窗口 `W` 均存在同前缀分叉见证，使得任何有限阶马尔可夫监控不可认证安全（`nonMarkovian_truncation_fiberSplit`、`nonMarkovian_monitor_impossibility`、`nonMarkovian_any_window_fiberSplit_for_unbounded`）。
- **指数核精确最小安全窗口 `W*`（`理 ⊢`）：** 对指数衰减核 `K τ = K₀ * r^τ`（`0 < r < 1`），封闭几何级数尾界（`expKernel_tail_echo_le`）给出尖锐阈值 `minSafeWindow`（`minSafeWindow_iff_tailBound_le`、`expKernel_safe_truncation_restored`、`expKernel_window_strict_optimality`）。
- **开放载体加权点测度与分裂稀释壁垒（`理 ⊢`）：** 载体出生、质量守恒分裂与合并保持总质量与 Volterra 平衡不变（`birthCarrier_preserves_and_shifts`、`splitCarrier_preserves_mass_and_volterra`、`mergeCarriers_preserves_mass_and_volterra`），但无约束分裂必然令单载体质量跌破 `carrierFloor`（`single_split_dilution_floor_breach_wall`、`carrier_config_dilution_pigeonhole_wall`、`iterated_split_dilution_floor_breach_wall`）。
- **主见证与双边界（`理 ⊢`）：** `volterra_open_carriers_master_witness`、`volterra_finite_prefix_wall`（`验 ⊭`）与 `volterra_evaluative_nonentailment`（`独 ⊭`）。

---

## 5. 支柱三 — 无坐标连续谱毯自组装（`CoordinateFreeSpectralBlanket.lean`）

- **无标记 `Equiv.Perm V` 置换不变电导（`理 ⊢`）：** `permuteKernel_mul`、`conductance_nonneg`、`conductance_le_one`、`cutFlux_compl` 与 `conductance_permute_invariant` 证明无预设坐标对称核的精确重标记不变性。
- **宏观观测量 `obsB` 与可逆步漏出（`理 ⊢`）：** `obsB_permute`、`obsB_markovStep_sub_obsB`、`obsB_markovStep_drift_le` 与 `indSet_leakage_eq_conductance` 将示性函数单步漏出精确等同于 `conductance W B`。
- **离散 Dirichlet 能量与中心模态 Rayleigh 界（`理 ⊢`）：** `dirichletEnergy_nonneg`、`rayleighQuotient_indSet`、`centeredMode_orthogonal`、`centeredMode_rayleigh_eq` 与 `centeredMode_rayleigh_le_two_mul` 证明低电导切割必然诱导出体积正交慢模态。
- **均匀混合扩展图不可能性墙（`理 ⊢`）：** 当满足 `IsExpander W φ₀`（`φ₀ > 0`）时，全图不存在任何 `< φ₀` 的低电导/低漏出边界（`expander_no_low_conductance_cut`、`expander_no_low_leakage_boundary`、`expander_centered_rayleigh_lower_bound`），在 `Fin 4` 上由 `uniformKernel_isExpander` 与 `twoClusterKernel_low_conductance` 显式对照见证。
- **主见证与双边界（`理 ⊢`）：** `coordinate_free_spectral_blanket_master`、`fin4_spectral_blanket_master_witness`、`spectral_blanket_finite_prefix_wall`（`验 ⊭`）与 `spectral_blanket_evaluative_nonentailment`（`独 ⊭`）。

---

## 6. Crux 三步可操作化与预注册证伪试界场（`用 ▷`）

### 6.1 `07 §4.7` Crux 三步可操作化

1. **通过共享基底与托管机制压缩伪单向外溢：** 当看似单向的作用实际经由延迟记忆（`Volterra`）、共享空间膜（`ContinuousStochasticNucleation`）或涌现谱毯（`CoordinateFreeSpectralBlanket`）发生回流时，通过共享基底或托管机制使因果反馈显性化并纳入互惠内生视野（`reachesAlong` / `EndoRelevantAt`）。
2. **在[`敞镜 Open Mirror`](../../../tools/non_sovereign_mirror/README.md) 中暴露 `unvoiced_parties` 对抗 `foreseen_scope_rewards_willful_blindness`：** 基于 [`CruxAndInvarianceDissection.foreseen_scope_rewards_willful_blindness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary/CruxAndInvarianceDissection.lean)，`Open Mirror`（[`tools/non_sovereign_mirror/README.md`](../../../tools/non_sovereign_mirror/README.md) `mirror_reflect` `observations.unvoiced_parties`）在非主权 `AirGapCut` 下把未发声承受方直接呈现在 `缺` 通道中。
3. **保持 [`THEWAY.md`](../../../THEWAY.md) 非标量化：** 基于 [`THEWAY.md`](../../../THEWAY.md) 与 `ParamIndep.cannot_entail`（`独 ⊭`），彻底单向/终代外立向（`向〔生〕 ∅_dyn`）始终不坍缩为动力学目标或标量奖励函数。

### 6.2 预注册证伪试界场（`experiments/continuous-nucleation-volterra-emergence-lab/`，`用 ▷`）

在 `N = 40` 留出种子 `89101..89140` 上运行（`FREEZE-SPEC.json` SHA-256 `b112e890af20c6f315bf1a0c6ed6f4005b9d3f037a5e3867418d20f5ea9827b2`，`6/6` 假设 `SUPPORTED`、`4/4` 朴素论断 `DEFEATED`、`6/6` 单元测试 `-B -O -W error` 通过，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`、`DYNAMICS_GUARDED_ORIENTATION_OPEN = True`）：

- **Track A（空间成核 vs. 平均场锁死）：** `A0_lattice_membrane_live` 成核 `39/40`（`mean_x = 0.9428`、`active_frac = 0.9815`、`spatial_std = 0.1033`），对比 `A1_mean_field_lock` `0/40`（`p = 3.64e-12`）、`A2_wall_frozen_zero`（`同`）`40/40` 锁死于 `0.0`、`A3_wall_chaos_melt`（`乱`）`40/40` 熔毁（`spatial_std = 0.4353`）与 `A4_wall_global_broadcast` `0/40`。
- **Track B（Volterra 记忆与分裂稀释）：** `B1_exp_markov_safe`（`W=20 >= W*=14`）`40/40` 长期存续（`mean end R = 30.81`），对比 `B2_powerlaw_fibersplit_wall`（`tau^-0.55`）在有限马尔可夫窗口 `40/40` 误通过后 `40/40` 延迟崩塌（`mean end R = -14.90`、`p = 1.82e-12`）；`B3_guarded_split_merge` `40/40` 质量守恒且守住 `>=0.25` 下限，对比 `B4_split_dilution_wall` `40/40` 质量守恒却 `40/40` 跌破下限（`mean end min = 0.000132`）。
- **Track C（无坐标连续自组装，`EMP1` `E2`）：** `C0_block_self_assembly` `40/40` 电导下降（`Phi: 0.4965 -> 0.0291`、Rayleigh `0.0544`）、`40/40` 置换不变（`max err = 2.78e-17`）、`36/40` 涌现 `VetoGuardedOrder`（加法对比 `0/40`），对比 `C1_wall_uniform_expander`（`0/40`、`Phi = 0.5453`、`p = 2.91e-11`）与 `C2_wall_thermal_dispersion`（`0/40`、`Phi = 0.4748`、`p = 2.91e-11`）。

---

## 7. 第一性原理形式闭合（`IT12H`，`order: 384`，`理 ⊢`）

`IT12H` 在 `Item12ScopePhaseBoundary` 内（`+0` 净新增 Lean 包、`0` SCC 环）通过四个 `L2` Mathlib 子模块补齐第一性原理推导与跨层核桥：

1. **微观可逆马尔可夫成核（`MicroscopicMarkovNucleation.lean`，静态 `65` 定理 / `94` 声明）：**
   - 在 `Fin (N + 1)` 上定义逆温度 `β = 1 / ε > 0` 与双稳态离散势 `U` 下的可逆懒 Metropolis 生灭链，证明行随机性（`metropolisKernel_row_sum`）、严格细致平衡（`metropolisKernel_detailed_balance`）与 Gibbs 测度不变性（`metropolisKernel_gibbs_invariant`）。
   - 求解封闭形式离散 Poisson 首中时方程（`exactHittingTime_solves_poisson`、`exactHittingTime_step_eq`、`meanHittingTimeFrom_solves_poisson`），不预先假定 Arrhenius 公式而直接**导出** Freidlin–Wentzell 指数下界与多项式前因子上界（`freidlin_wentzell_lower_bound`、`freidlin_wentzell_exact_upper_bound`、`microEscapeRate_arrhenius_sandwich`），建立亚稳态时间尺度分离（`metastable_timescale_separation`）与内生活逆温度窗口（`living_temp_window_sufficient`、`living_temp_window_nonempty_of_barrier_gap`），对比冻结 `同` 墙（`frozen_wall_microEscape_tendsto_zero`）与混沌 `乱` 墙（`chaos_wall_collapse_breaches`），附 `N = 2` / `N = 3` 数值见证、`验 ⊭`（`markov_nucleation_finite_prefix_noncertification`）与 `独 ⊭`（`markov_nucleation_paramIndep_nonentailment`）。
2. **完整双侧离散 Cheeger 不等式、多步懒混合与可塑性对称破缺分叉（`CheegerAndPlasticityBifurcation.lean`，静态 `86` 定理 / `111` 声明）：**
   - 经由体积中位数平移（`exists_vol_median`）、正负平方拆分与水平集 coarea 层饼恒等式（`coareaVolSum_eq`、`coareaCutSum_eq`）证明完整双侧离散 Cheeger 不等式 `(1 / 2) * φ_W^2 ≤ λ₂ ≤ 2 * φ_W`（`two_sided_discrete_cheeger_inequality`、`cheeger_lower_bound`、`spectralGap_le_two_mul_cheegerConstant`）。
   - 证明多步懒马尔可夫方差指数衰减 `volNormSq W (lazyIter W t f) ≤ (1 - λ₂ / 2) ^ (2 * t) * volNormSq W f`（`lazyIter_volNormSq_decay`、`lazyIter_cheeger_exponential_mixing`）及低电导慢捕获下界（`lazyIter_indSet_obsB_lower`、`lazyIter_centered_trapping_volNormSq`）。
   - 形式化自置换对称初始核 `W₀` 出发的 Hebbian/乘性可塑性对称破缺：亚临界（`τ < κ`）电导率以 `(τ / κ)^t` 指数趋零并自发涌现谱毯（`subcritical_plasticity_symmetry_breaking`），超临界（`κ < τ`）与对称热均质化（`thermalHomogenize_destroys_blanket_wall`）则摧毁一切低电导边界，附 `Fin 4` 见证、`验 ⊭`（`cheeger_bifurcation_finite_prefix_wall`）与 `独 ⊭`（`cheeger_bifurcation_evaluative_nonentailment`）。
3. **连续时间 Volterra 积分回声与 Galton–Watson 分支动力学（`ContinuousTimeVolterraAndBranching.lean`，静态 `46` 定理 / `73` 声明）：**
   - 基于 `MeasureTheory.intervalIntegral` 形式化连续时间 Volterra 储备 `volterraReserveCont`：奇异幂律记忆核 `c * (1 + τ)^(-α)`（`0 < α < 1`）即使在瞬时收支平衡（`d τ ≤ s τ`）下仍在显式有限时间击穿下限（`powerLaw_matched_balance_collapse_at_time`、`powerLaw_matched_balance_collapse_wall`），而指数衰减核 `K₀ * exp(-λ * τ)` 在显式最小安全窗口 `minSafeWindowCont` 之上恢复有界性（`minSafeWindowCont_iff_tailBound_le`、`expKernelCont_safe_truncation_restored`），并保留连续 `FiberSplit` 不可截断壁垒（`cont_nonMarkovian_truncation_fiberSplit`、`powerLaw_any_window_fiberSplit`）。
   - 形式化 Galton–Watson 开放载体分支期望与方差闭式（`gwVariance_closed_form`）：亚临界（`μ < 1`）指数灭绝（`subcritical_expectedCarriers_tendsto_zero`）对比超临界（`1 < μ`）无门控分裂稀释击穿单载体下限（`supercritical_ungated_dilution_wall`）及更新门控保持下限（`renewalGated_share_preserves_floor`），附 `验 ⊭`（`contVolterra_finite_prefix_wall`）与 `独 ⊭`（`contVolterraBranching_evaluative_nonentailment`）。
4. **第一性原理 `L2 -> L1` 核心内核桥（`FirstPrinciplesToKernelBridge.lean`，静态 `20` 定理 / `41` 声明）：**
   - 将谱毯 `obsB` 与懒马尔可夫转移直接映入 `Becoming.Kernel.Modal.Closed` / `quotRel`（`zero_conductance_modal_closed_and_quotRel`）对比正电导 `FiberSplit`（`positive_conductance_obsB_fiberSplit`）。
   - 将连续时间 Volterra 安全窗口 `W ≥ minSafeWindowCont` 嵌入 `Becoming.Kernel.Modal.Gfp` 与 `Becoming.Viability.Kernel`（`expKernelCont_safe_window_in_gfp_and_viability`）对比幂律击穿（`powerLaw_collapse_breaches_gfp_and_viability`）。
   - 将微观马尔可夫亚稳窗口与半透膜降张力对接至 `ContinuousStochasticNucleation.living_noise_window_iff`（`micro_temp_window_implies_cnt_living_noise_window`、`membrane_reduction_bridges_micro_and_cnt_windows`）与 `Becoming.ClosedCapture` 逃逸/闭锁二分（`markov_nucleation_breaks_closed_capture_lock`、`markov_pocket_viability_and_backflow_dichotomy`），由 `first_principles_grand_unification_master` 统合 `验 ⊭`（`first_principles_prefix_noncertification_holds`）与 `独 ⊭`（`first_principles_unified_evaluative_nonentailment`）。
