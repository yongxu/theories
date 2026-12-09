# 深水动力学：非平衡稳态流、连续态 Langevin/SGD 与动态开放载体谱涌现（`Item12ScopePhaseBoundary`，看板行 `IT12I`）

[首页](../../../README.zh.md) · [English](DEEP-WATER-NONEQUILIBRIUM-LANGEVIN-DYNAMIC-GRAPH.md) · [Item 12 与 Crux 总汇](ITEM12-AND-CRUX-SYNTHESIS.zh.md) · [连续成核与谱涌现](CONTINUOUS-NUCLEATION-VOLTERRA-AND-SPECTRAL-EMERGENCE.zh.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [敞镜 Open Mirror](../../../tools/non_sovereign_mirror/README.md) · [试界场实验](../../../experiments/deep-water-dynamics-falsification-lab/README.md)

*2026 年 12 月 9 日（`Row IT12I`，`order: 399`，`+0` 净新增 Lean 包）。在 [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) 内净增 3 个深水 `L2` Mathlib 子模块（`NonEquilibriumFlowAndQuasipotential`、`ContinuousStateLangevinAndNonConvexSGD`、`DynamicGraphSpectralEmergence`——新增 `+261` 条内核定理 / `+480` 项声明，全包经 Lean `v4.30.0-rc2` 内核核验共 `943` 条作者定理 / `1031` 项定义与类型 = `1974` 项作者声明，覆盖 `20` 文件：`3 L1` 零公理 + `16 L2` Mathlib + 根模块；[验凭](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/item12-scope-phase-boundary-verification.json) UTC `20261209T125628.961665Z`、SHA-256 `40281d941f9e2ade999bab1af9c179f21f5497828e8fab98e2b2bc8b0c6e50db`、`tampers_checked: true`、`26/26` 篡改负测 PASS、零警告），并配套纯标准库预注册证伪实验 [`experiments/deep-water-dynamics-falsification-lab/`](../../../experiments/deep-water-dynamics-falsification-lab/README.md)（`spec.json` SHA-256 `08fa89008511ef80e5de1c2179fc137f0b5caa6850793e72d45e6f092f512a50`，`N = 40` 留出种子 `91101..91140`，`6/6` 假设 `SUPPORTED`、`4/4` 朴素论断 `DEFEATED`、`6/6` 单元测试 `-B -O -W error` 通过）。*

*下文每条论断均严格标注认识论位置（`理 ⊢` Lean 4 机器已证、`用 ▷` 预注册试界场实测、`验 ⊭` 模型–世界边界、`独 ⊭` 律义边界、`向〔生〕 ∅_dyn` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改且绝不标量化。*

---

## 1. 总览：超越细致平衡、离散格点与固定图结构（`公 ⇄`）

`IT12I` 在现有 [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) 内（`+0` 净新增 Lean 包）进一步补全此前平衡态、离散态空间与固定图假设之外的三条深水动力学支柱：

1. **支柱一 — 非平衡稳态流、Schnakenberg 熵产生、TUR 与准势（`NonEquilibriumFlowAndQuasipotential.lean`，`L2` Mathlib，`96` 内核定理 / `62` 定义与类型 = `158` 声明）：** 放开细致平衡约束而保留稳态测度。分解稳态边通量 `F = S + J`（`ness_flux_decomp`），证明 Kirchhoff 流守恒（`ness_kirchhoff_conservation`）、Fill 加法与乘法可逆化及单步方差收缩 `Var_pi(f) - Var_pi(P f) = E_M(f)`（`ness_var_step_identity`）、Schnakenberg 熵产生 `σ ≥ 0`（`ness_entropyProd_nonneg`、`ness_entropyProd_eq_zero_iff`）、精确有限态热力学不确定性关系 `2 J_d^2 ≤ A_d * σ`（`ness_tur_bound`）、有向最短作用量准势三角不等式（`ness_quasipotential_triangle`）对比细致平衡对称性（`ness_quasipotential_detailed_balance`），并在异质 `Fin 3` 驱动三环上显式见证均匀稳态 `π = 1/3`、严格方向性准势不对称 `V(0, 1) < V(1, 0)`（`ness_cycleKernel_quasipotential_asymm`）以及相对加法可逆化 `A` 的严格谱加速与输运优势（`ness_cycleKernel_spectral_accel`、`ness_cycleKernel_transport_beats_addRev`）。
2. **支柱二 — 连续态过阻尼 Langevin、离散 Onsager–Machlup 作用量与非凸 SGD（`ContinuousStateLangevinAndNonConvexSGD.lean`，`L2` Mathlib，`87` 内核定理 / `104` 定义与类型 = `191` 声明）：** 从有限状态马氏链推进至 `Fin d → ℝ` 连续欧氏动力学。证明离散 Onsager–Machlup 作用量与精确高斯 Girsanov 路径密度比（`langevin_girsanov_path_ratio`）、含显式 `O(L * η)` 离散化修正的上坡势垒下界（`langevin_omAction_uphill_barrier_lower`）、非凸 `L`-光滑期望下降（`sgd_expected_descent`）与局部 PL 几何收缩至 `L * T * d / μ` 噪声球（`sgd_pl_isotropic_noise_ball`）、严格鞍点放大与有限步逃逸（`sgd_saddle_finite_step_escape` 对比确定性梯度陷阱 `sgd_gdIter_stationary_trapped`）、多通道对数势垒 `VetoGuardedOrder` 子水平存活性（`sgd_veto_sublevel_viability`）、稳定性边缘过冲壁垒 `η > 2/L`（`WALL_LANGEVIN_EOS`、`langevin_eos_overshoot_wall`），以及具体双侧活温度窗口 `(T_min, T_max)`（`continuous_langevin_nonconvex_sgd_master`）。
3. **支柱三 — 动态开放载体谱涌现与超临界过分裂壁垒（`DynamicGraphSpectralEmergence.lean`，`L2` Mathlib，`78` 内核定理 / `53` 定义与类型 = `131` 声明）：** 从固定顶点集推进至 `ℕ` 上动态 `OpenCouplingGraph`，证明严格 `Equiv.Perm ℕ` 置换不变性（`dynGraph_conductance_permute`、`dynGraph_rayleighQuotient_permute`）及动态算子 `dynGraph_birth`、`dynGraph_split`、`dynGraph_merge`（精确储备守恒与拉回 Dirichlet 能量守恒 + Rayleigh 收缩 `dynGraph_merge_dirichlet_pullback`、`dynGraph_merge_rayleigh_contraction`）和 `dynGraph_plasticityStep`。证明有丝分裂出芽加强谱毯（`dynGraph_budding_blanket_preservation`：`w_sib > 0` 保持外割不变并严格降低电导率），对比无更新过分裂稀释与弱姊妹耦合解离壁垒（`WALL_DYN_OVERSPLIT`、`dynGraph_wall_oversplit_dilution`、`dynGraph_wall_weak_sibling_fragmentation`），并给出由 2 节点演化至 4 节点双毯且直连 `Becoming.Kernel.Modal.Closed` 与 `FiberSplit` 的构造性见证（`dynamic_graph_spectral_emergence_master`）。

---

## 2. 二维骨架中的落位

| 二维域 | `IT12I` 对应内容 | 锚点 |
|---|---|---|
| **`理 ⊢`（形式化理论）** | 在 `Item12ScopePhaseBoundary` 内 `+0` 净新增包扩展 3 个 `L2` Mathlib 子模块（`NonEquilibriumFlowAndQuasipotential`、`ContinuousStateLangevinAndNonConvexSGD`、`DynamicGraphSpectralEmergence`），覆盖 `20` 个文件（`3 L1` 零公理 + `16 L2` Mathlib + 根模块；内核核验共 `943` 条作者定理 / `1031` 项定义与类型 = `1974` 项作者声明，[验凭](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/item12-scope-phase-boundary-verification.json) UTC `20261209T125628.961665Z`、SHA-256 `40281d941f9e2ade999bab1af9c179f21f5497828e8fab98e2b2bc8b0c6e50db`、`26/26` 篡改负测 PASS）。 | [`Item12ScopePhaseBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary.lean) |
| **`用 ▷`（试界场实测）** | 预注册纯标准库确定性证伪实验（`N = 40` 留出种子 `91101..91140`，`spec.json` SHA-256 `08fa89008511ef80e5de1c2179fc137f0b5caa6850793e72d45e6f092f512a50`，`6/6` 假设 `SUPPORTED`、`4/4` 朴素论断 `DEFEATED`、`6/6` 单元测试 `-B -O -W error` 通过）。 | [`README.md`](../../../experiments/deep-water-dynamics-falsification-lab/README.md)、[`summary.json`](../../../experiments/deep-water-dynamics-falsification-lab/results/summary.json) |
| **`验 ⊭`（模型–世界边界）** | 有限通过前缀永不能替未见视野、无限时间混合或现实部署签发安全证书（`ness_finite_prefix_wall`、`langevin_finite_prefix_noncertification`、`dynGraph_finite_prefix_wall`、`NEVER_CERTIFIED_BY_FINITE_LOGS = True`）。 | [`check_item12_scope_phase_boundary.py`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/check_item12_scope_phase_boundary.py) |
| **`独 ⊭`（律义边界）** | 非平衡驱动流、`VetoGuardedOrder` 势垒存活性与动态图有丝分裂均不逻辑蕴含对无耦合他者的伦理立向（`ness_evaluative_nonentailment`、`langevin_paramIndep_nonentailment`、`dynGraph_evaluative_nonentailment`、`DYNAMICS_GUARDED_ORIENTATION_OPEN = True`）。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`向〔生〕 ∅_dyn`（开放立向）** | [`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改且绝不标量化。 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | 将非平衡驱动、非凸随机优化与拓扑开放载体生长统一到同一相界底图。 | 第 3–6 节 |

---

## 3. 支柱一 — 非平衡稳态流、TUR 与准势（`NonEquilibriumFlowAndQuasipotential.lean`）

- **通量分解与 Fill 可逆化（`理 ⊢`）：** 将稳态边通量 `F i j = pi i * P i j` 拆分为对称往来流 `S` 与反对称净流 `J`（`ness_flux_decomp`），证明 Kirchhoff 节点守恒（`ness_kirchhoff_conservation`）、时间反演伴随 `P*` 及加法/乘法可逆化 `A = (P + P*)/2`、`M = P* P`、Dirichlet 能量不变性 `E_P(f) = E_A(f)`（`ness_dirichlet_addRev_eq`）与 Fill 单步方差收缩恒等式 `Var_pi(f) - Var_pi(P f) = E_M(f)`（`ness_var_step_identity`）。
- **Schnakenberg 耗散与有限态 TUR（`理 ⊢`）：** 证明尖锐对数均值不等式 `2 (a - b)^2 / (a + b) ≤ (a - b) log(a / b)`（`ness_log_mean_ineq`）、熵产生非负性（`ness_entropyProd_nonneg`）、零耗散等价于细致平衡（`ness_entropyProd_eq_zero_iff`）以及精确离散热力学不确定性关系 `2 J_d^2 ≤ A_d * σ`（`ness_tur_bound`、`ness_zero_dissipation_no_current`）。
- **准势不对称与谱加速（`理 ⊢`）：** 证明路径作用量指数表达（`ness_pathProb_eq_exp_neg_action`）、准势三角不等式（`ness_quasipotential_triangle`）与细致平衡对称性（`ness_quasipotential_detailed_balance`），并在异质 `Fin 3` 驱动三环上见证均匀 `π = 1/3` 下的严格方向性不对称 `V(0, 1) < V(1, 0)`（`ness_cycleKernel_quasipotential_asymm`）与相对 `A` 的严格谱加速/输运优势（`ness_cycleKernel_spectral_accel`、`ness_cycleKernel_transport_beats_addRev`），由主定理 `nonequilibrium_flow_quasipotential_master` 统合。

---

## 4. 支柱二 — 连续态 Langevin 与非凸 SGD（`ContinuousStateLangevinAndNonConvexSGD.lean`）

- **Onsager–Machlup 与离散 Girsanov（`理 ⊢`）：** 证明精确高斯路径密度比 `pathWeight(P, γ) / pathWeight(P', γ') = exp(-(OM(P, γ) - OM(P', γ')) / T)`（`langevin_girsanov_path_ratio`）以及含 `O(L * η)` 步长修正的连续态上坡势垒下界（`langevin_omAction_uphill_barrier_lower`）。
- **非凸下降、PL 噪声球与鞍点逃逸（`理 ⊢`）：** 证明零均值符号翻转扰动下的单步期望下降（`sgd_expected_descent`）、局部 PL 条件下的各向同性噪声球 `L * T * d / μ` 几何收敛（`sgd_pl_isotropic_noise_ball`）、确定性梯度陷入严格鞍点（`sgd_gdIter_stationary_trapped`）对比有限步鞍点逃逸（`sgd_saddle_finite_step_escape`）。
- **多通道否决势垒、`WALL_LANGEVIN_EOS` 与活温度窗口（`理 ⊢`）：** 证明子水平集通道下限保底定理（`sgd_veto_sublevel_viability`）、稳定性边缘步长过冲壁垒 `η > 2/L`（`langevin_eos_overshoot_wall`）及双侧活温度窗口 `(T_min, T_max)` 构造性见证（`continuous_langevin_nonconvex_sgd_master`、`langevin_concrete_living_window_master_witness`）。

---

## 5. 支柱三 — 动态开放载体谱涌现（`DynamicGraphSpectralEmergence.lean`）

- **`Equiv.Perm ℕ` 不变动态图算子（`理 ⊢`）：** 证明电导率、Dirichlet 能量、Rayleigh 商与总储备的置换不变性（`dynGraph_conductance_permute`、`dynGraph_rayleighQuotient_permute`、`dynGraph_totalReserve_permute`），形式化 `dynGraph_birth`、`dynGraph_split`、`dynGraph_merge`（精确拉回 Dirichlet 不变性与 Rayleigh 收缩 `dynGraph_merge_dirichlet_pullback`、`dynGraph_merge_rayleigh_contraction`）以及 `dynGraph_plasticityStep`。
- **出芽增强谱毯 vs. `WALL_DYN_OVERSPLIT`（`理 ⊢`）：** 证明 `w_sib > 0` 的有丝分裂保持外割不变同时令毯内体积增加 `2 w_sib`，严格降低谱毯电导率（`dynGraph_budding_blanket_preservation`）；反之若无更新则过分裂必击穿单载体储备下限（`dynGraph_wall_oversplit_dilution`），若 `w_sib` 低于阈值则子代发生解离坍塌（`dynGraph_wall_weak_sibling_fragmentation`、`dynGraph_singleton_conductance_eq_one`）。
- **动态生长见证与核心核桥（`理 ⊢`）：** 将 2 节点种子经 `split + birth + plasticity` 演化为 4 节点双毯开放载体（`{1, 2}` vs. `{3, 4}`），并直接映入 `Becoming.Kernel.Modal.Closed` 与 `FiberSplit`（`dynamic_graph_spectral_emergence_master`）。

---

## 6. 预注册证伪试界场（`experiments/deep-water-dynamics-falsification-lab/`，`用 ▷`）

在 `N = 40` 留出种子 `91101..91140` 上运行（`spec.json` SHA-256 `08fa89008511ef80e5de1c2179fc137f0b5caa6850793e72d45e6f092f512a50`，`6/6` 假设 `SUPPORTED`、`4/4` 朴素论断 `DEFEATED`、`6/6` 单元测试 `-B -O -W error` 通过，`NEVER_CERTIFIED_BY_FINITE_LOGS = True`、`DYNAMICS_GUARDED_ORIENTATION_OPEN = True`）：

- **支柱一（非平衡三环）：** `40/40` 满足 Kirchhoff 守恒（`max_err = 3.47e-17`）与 TUR（`mean ratio = 0.6898`、`max = 0.7405 ≤ 1`），`40/40` 在均匀稳态 `π = (1/3, 1/3, 1/3)`（`max_err = 5.55e-17`）下呈现严格准势不对称 `V_P(0, 1) < V_P(1, 0)`（均值 `1.2476 < 1.5739`，`p = 1.82e-12`，推翻 `NC1`），`40/40` 异质非平衡环满足 `r(P) < r(A)`（`0.4253` vs. `0.4563`，`p = 1.82e-12`，推翻 `NC2`）。*诚实边界留存：* 在对角保持率均匀的纯循环三环（`c_stay = 0.40, c_fwd = 0.45, c_bwd = 0.15`）上，`40/40` 种子测得 `r(P_circ) = 0.2784 > r(A_circ) = 0.1000`——超越 `A` 的谱加速依赖耦合到环流的对角异质性。
- **支柱二（Langevin/SGD + Veto）：** `P2_live_langevin_veto`（`η = 0.05 < 2/L = 0.3301`、`T = 0.02`）`40/40` 逃出严格鞍点 `(0, 0)`、精确吻合离散 Girsanov 路径比（`max_err = 1.56e-13`）、`40/40` 进入 PL 噪声球并守住全部通道下限；反之 `P2_wall_eos_overshoot`（`η = 0.52 > 2/L`、`WALL_LANGEVIN_EOS`，推翻 `NC3`）与高温 `T = 1.8` `40/40` 击穿安全下限（`p = 1.82e-12`），极低温 `T = 1e-22` 在有限步长内困守鞍点（`0/40` 逃逸）。
- **支柱三（动态 `OpenCouplingGraph`）：** `P3_budding_guarded_viable` `40/40` 储备守恒（`max_err = 7.11e-15`）、置换不变（`max_err = 1.39e-17`）、电导收紧（`1.0000 -> 0.0605 -> 0.0244`）、子代存活（`mean min reserve = 4.5800 ≥ 1.5`）并严格保持 `merge` 拉回 Dirichlet 能量（`max_err = 7.11e-15`）；反之 `P3_wall_oversplit_no_renewal`（`40/40` 总储备守恒却 `40/40` 跌破 `< 1.5` 下限、`mean min = 0.9539`，`p = 1.82e-12`）与 `P3_wall_weak_sibling`（`40/40` 解离、`escape_ratio = 0.9833`、`singleton conductance = 1.0000`）推翻 `NC4`。
