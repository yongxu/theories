# 结构轴与跨尺度重整化统一理论（`SCALE-RENORMALIZATION` · 任务行 `RG1` + `RG2`）

[首页](../../../README.zh.md) · [English](SCALE-RENORMALIZATION.md) · [形式化核心 `KERNEL`](../KERNEL.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [结构基 `StructuralBasis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-basis/StructuralBasis.lean) · [因果流物理](CAUSAL-FLOW-PHYSICS.zh.md) · [互依生成](INTERCONNECTED-BECOMING.zh.md) · [必然律与信息损失](INEVITABLE-LAWS-AND-LOSS.zh.md) · [术语标准](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md)

*2026 年 12 月 5–6 日（任务行 `RG1` + `RG2`，锚定于 [Ren 12 月 5 日方向指示](../../../sources/15-codex-theory-conversations/2026-12-05-unified-structural-axes-and-cross-scale-renormalization.md) 与 [Ren 12 月 6 日完整时间尺度自相似边界指示](../../../sources/15-codex-theory-conversations/2026-12-06-complete-time-scale-self-similarity-boundary.md)）。*

> **核心命题——一个耦合时空重整化系统（`(Unfolding, R_{k, π})`）：**
> 我们不需要在物理、生物、认知与对齐之间堆砌互不相干的“图谱”。演化生成中的核心结构轴——**过去–现在–未来轴**、**结构–动态轴**、**波–粒子 / 互补轴**、**局部–整体轴**、**粗–细轴**、**开放–封闭轴**、**快–慢轴**与**双向因果贯通轴**——全部从**同一个统一数学对象**推导出来：即带时间步块 $k \ge 1$ 与空间粗粒化投影 $\pi$ 的时空重整化态射 $R_{k, \pi} : U_1 \to U_2$。
> 在时间、尺度与抽象维度上，**“什么保持跨尺度自相似”与“什么必然发生破缺或轴旋转”**满足精确的**跨尺度三分界（Three-Way Trichotomy）**：
> 1. **严格跨尺度自相似（Self-Similarity）：** 在 `ExactLifting`（以及次临界扰动 $\alpha < 1$、Willems 小增益 $\gamma_1\gamma_2 \le 1$ 或经典 Pinch 不动点）下，模态闭包、`Gfp` 永恒存续、`AG EF` 开放未来、耗散不等式与基范数 DPI 原样跨尺度保持。
> 2. **定量与纤维不可约破缺（Breaking）：** 宏观证书能精确还原微观 `Gfp` 存续性，**当且仅当**微观 `Gfp` 核在投影纤维等价 `FiberRel R.proj` 下封闭（`rg_macro_pullback_exact_iff_fiber_closed`）；一旦出现纤维分裂（`FiberSplit`）、盲纤维自上而下强加（`blind_top_down_imposition_breaks_micro_viability`）或超临界放大（$\alpha > 1$、$\gamma_1\gamma_2 > 1$），跨尺度自相似必然破缺。
> 3. **定性轴旋转与代数坍缩（Axis Rotation & Collapse）：** 跨尺度粗粒化会把微观快**动态**凝结为宏观不变**结构**，同时把微观静态**结构**旋转为宏观活跃**动态**（`axis_rotation_fast_dynamics_to_slow_structure`）；把 $k$ 步微观历史折叠为一步宏观**现在**跃迁（`temporal_folding_micro_history_to_macro_present`）；并把量子波相干可见度 $V(\rho)$ 指数级退相干至经典幂等不动点，使微观测不准/不对易障碍（`pauli_xz_no_joint_povm`）在宏观全部消解为联合相容（`quantum_to_classical_rg_axis_collapse`）。

---

## 1. 统一架构与跨尺度三分界

```mermaid
flowchart TD
    Core["耦合时空重整化系统<br/>生成展开 U + 重整化态射 R_{k, π} (时间步块 k ≥ 1, 空间投影 π)"]

    Core --> R1["分支 1 · 跨尺度自相似<br/>ExactLifting · 纤维封闭 · α < 1 · γ₁γ₂ ≤ 1<br/>保持 Modal.Closed、Gfp、AG EF、耗散律与 DPI"]
    Core --> R2["分支 2 · 跨尺度破缺<br/>FiberSplit · 盲纤维下行强加 · α > 1 · γ₁γ₂ > 1<br/>证伪宏观监控器并逃逸有限子水平集"]
    Core --> R3["分支 3 · 轴旋转与代数坍缩<br/>快动态 ↔ 慢结构 · k 步历史 → 宏观现在<br/>波可见度 V(ρ) → 0 退相干至经典 Pinch (L3 → L2)"]

    Axes["不可归约结构轴（Padoa / ParamIndep 独立性）<br/>过去–现在–未来 · 结构–动态 · 局部–整体<br/>粗–细 · 双向贯通 · 情境非粘合"]
    Core --> Axes
    Axes --> Diag["内部观察者之墙<br/>Lawvere 对角缺口 gap_unsaid + 有限鸽巢碰撞"]

    R1 & R2 & R3 -. "受限于" .-> FW1["防火墙 1（FinitePrefixFirewall）<br/>有限前史 T 永不担保永恒跨尺度自相似"]
    R1 & R2 & R3 -. "独立于" .-> FW2["防火墙 2（ParamIndep · metaethical_firewall_universal）<br/>动力学与重整化永不推出 生生 或 Unrestricted"]
```

---

## 2. 所有结构轴如何从 `(Unfolding, R_{k, π})` 统一长出

| 结构轴 | 微观 / 单尺度形态 | 跨尺度重整化行为与核心定理 | 机检 Lean 锚点 |
|---|---|---|---|
| **过去–现在–未来轴** | `pastReach`（`«所闭» («逆» step)`）、单步跃迁 `step`、`reach`（`«所闭» step`） | `TimeReversible` 使过去与未来重合；任何 `Closed` 吸锁严格打破时间可逆性；$k$ 步微观历史折叠为一步宏观“现在”跃迁 | `pastReach_iff_reverse_reach`, `reversible_past_eq_future`, `absorbing_trap_breaks_reversibility`, `temporal_folding_micro_history_to_macro_present` |
| **结构–动态与快–慢轴** | `LivingDance` 中的 `Gfp` 存续（结构）与 `NonStagnant` 相变（动态） | 快尺度块内波动在 2 步重整化下凝结为宏观不变结构，而微观静态 `slow` 旋转为宏观活跃动态（`LivingDance`）；L2 快残差按 $\rho^n \to 0$ 凝结至慢流形；若快模式锁死则宏观存续崩塌 | `axis_rotation_fast_dynamics_to_slow_structure`, `fast_lock_collapses_macro_structure`, `l2_fast_residual_decays_to_slow_manifold`, `l2_slow_macro_dynamics` |
| **波–粒子与量子→经典轴** | 量子比特互补不等式 $V(\rho)^2 + Z(\rho)^2 \le 1$（波极 `|+⟩` 取 $V=1$，粒子极 `|0⟩` 取 $Z=1$）与 Pauli `X/Z` 联合测量禁戒 | 连续率双 Kraus 退相干通道 `dephaseChannel η` 严格保持 `traceDist` DPI 与粒子偏置 $Z$，令波可见度按 $\eta^n \to 0$ 衰减，在 $\eta=0$ 落于幂等经典不动点 `LayerJoins.pinch` 并恢复全效应联合相容 | `qubit_wave_particle_tradeoff`, `ketPlus_wave_pole`, `ket0_particle_pole`, `dephaseChannel_obeys_baseDist_dpi`, `dephaseChannel_iter_visibility_tendsto_zero`, `dephaseChannel_fixes_particle_bias`, `pinch_is_rg_idempotent_fixed_point`, `quantum_to_classical_rg_axis_collapse` |
| **局部–整体与耗散复合轴** | 任意 `Interchange` 有序尺度上的 `Network` 与 $k$ 步 `Trace` | 时间步块聚合（`trace_paired_le`）与空间网络汇集（`Network.pooled`）将耗散部件映为宏观耗散部件；Willems $\gamma_1\gamma_2 \le 1$ 担保核存续 vs. $\gamma_1\gamma_2 > 1$ 超临界逃逸 | `rg_dissipative_temporal_blocking`, `rg_dissipative_spatial_pooling`, `rg_willems_small_gain_vs_escape_trichotomy` |
| **粗–细与风险敏感连续轴** | `FiberRel R.proj` vs. `ExactLifting`；Donsker–Varadhan $\theta \in (0, \infty)$ | 宏观精确证书存在**当且仅当**微观 `Gfp` 在 `FiberRel` 下封闭；`FiberSplit` 证伪一切宏观监控器；$\theta \in (0,\infty)$ 单调贯通期望均值（$\theta \to 0^+$）与最坏极大极小（$\theta \to +\infty$） | `rg_macro_pullback_exact_iff_fiber_closed`, `rg_fiber_split_refutes_macro_cert`, `rg_non_lifting_breaks_viability_witness`, `rg_dv_averaging_to_minimax_axis` |
| **双向因果贯通轴** | 上行 `proj` 与下行 `gatedStep π` 组成的 `BidirectionalScaleLoop` | 纤维相容的下行门控保持微观 `LivingDance`；盲纤维自上而下指令（所有 $\pi$）必然在 1 步内击穿至少一条微观纤维的生存护栏 | `compatible_bidirectional_preserves_living_dance`, `blind_top_down_imposition_breaks_micro_viability` |
| **内部观察者之墙** | 自指观察者族 `ψ` 与有限编码流 `J : Nat → Nat` | 内部观察者永漏其对角线（`gap_unsaid`）、开放展开永不回返（`Unfolds.never_returns`）、有限编码必碰撞（`nat_pigeonhole_bounded`） | `internal_observer_diagonal_and_pigeonhole_wall` |

---

## 3. 结构轴的 Padoa 不可归约性（`AxisIndependence`）

每条独立性定理均通过 `Becoming.Kernel.Modal.ParamIndep.cannot_entail_dep`（零公理 `[]`）证明，确认各轴不可相互化约：
1. `axis_temporal_asymmetry_independent_of_closure`：`Closed` 不变量推不出时间可逆性（过去–未来对称轴独立）。
2. `axis_living_dynamics_independent_of_structure`：`Gfp` 结构存续推不出 `NonStagnant` 活性动态。
3. `axis_exact_self_similarity_independent_of_micro_viability`：微观 `Gfp` 存续推不出 `ExactLifting` 跨尺度自相似。
4. `axis_bidirectional_passthrough_independent_of_upward_soundness`：上行投影良定推不出联合下行生存。
5. `axis_contextual_incompatibility_independent_of_local_viability`：局部两两情境可满足推不出全局三情境粘合。

---

## 4. 模块账本、核验凭据、双防火墙与诚实边界

**已核验 Lean 4 凭据（`leanprover/lean4:v4.30.0-rc2` · 2026 年 12 月 6 日 · 任务行 `RG1+RG2`）：**
- 凭据 JSON：[`scale-renormalization-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/scale-renormalization-verification.json)（SHA-256：`def2279b513cc493bb0b2daa2dd03ebbc416597af480746a2a60174ab17496e5`）
- 总计：**`160` 条自证定理**（其中 `L1` 核心 **`110` 条严格零公理 `[]`**），**`322` 个自证声明**（`L1` 合并公理集 `[]`；`L2`/`L3`/根模块严格 `⊆ {Classical.choice, Quot.sound, propext}`），**`14` 项负向篡改与实时 Lean 语义墙测试全通过**（`tampers_checked: true`、`frozen_paths_checked_untouched: true`、`--check-only` 返回 `receipt_preserved: true`）。

| 模块 | 层级与公理策略 | 核验计数 | 范围与核心定理 |
|---|---|---|---|
| [`RenormalizationCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/RenormalizationCore.lean) | `L1`（仅 `Init`，**`0` 公理 `[]`**，零 Mathlib） | `19` 定理 · `47` 定义 | `stepPow`, `RGMorphism`, `rg_comp_exactLifting`, `rg_exact_preserves_gfp_viability`, `rg_exact_preserves_open_future`, `rg_dissipative_temporal_blocking`, `rg_dissipative_spatial_pooling_neutral`, `rg_macro_pullback_exact_iff_fiber_closed`, `rg_non_lifting_breaks_viability_witness` |
| [`AxisRotationAndDuality.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/AxisRotationAndDuality.lean) | `L1`（仅 `Init`，**`0` 公理 `[]`**，零 Mathlib） | `11` 定理 · `21` 定义 | `pastReach_iff_reverse_reach`, `reversible_past_eq_future`, `absorbing_trap_breaks_reversibility`, `temporal_folding_micro_history_to_macro_present`, `axis_rotation_fast_dynamics_to_slow_structure`, `fast_lock_collapses_macro_structure`, `compatible_bidirectional_preserves_living_dance`, `blind_top_down_imposition_breaks_micro_viability`, `internal_observer_diagonal_and_pigeonhole_wall` |
| [`AxisIndependence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/AxisIndependence.lean) | `L1`（仅 `Init`，**`0` 公理 `[]`**，零 Mathlib） | `12` 定理 · `10` 定义 | 5 条结构轴的 Padoa 独立性 + `l1_firewall1_finite_horizon_never_certifies_eternal_self_similarity` + `l1_firewall2_unified_axes_never_entail_normative_target` |
| [`StrideDivisibilityBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/StrideDivisibilityBoundary.lean) | `L1`（仅 `Init`，**`0` 公理 `[]`**，零 Mathlib） | `24` 定理 · `21` 定义 | `stepPow_mul_iff`, `rg_divisibility_preserves_exactLifting`, `rg_divisibility_preserves_gfp_viability`, `rg_divisibility_preserves_open_future`, `lax_divisibility_preserves_kernel`, `parity_even_stride_exactLifting`, `parity_odd_stride_no_macro_cert`, `stride_monotonicity_complete_boundary` |
| [`BilateralTower.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/BilateralTower.lean) | `L1`（仅 `Init`，**`0` 公理 `[]`**，零 Mathlib） | `44` 定理 · `35` 定义 | `BilateralTower`, `readsDelta_strict`, `readsDelta_cocycle`, `balances_coarser_bilateral`, `dissipative_coarser_bilateral`, `changes_within_relative`, `origin_aligned_stock_invariant`, `origin_aligned_global_change_ceiling`, `unaligned_bilateral_no_global_ceiling`, `bilateral_tower_complete_boundary` |
| [`PhaseTransitionAndRG.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/PhaseTransitionAndRG.lean) | `L2`（Mathlib `⊆ {Classical.choice, Quot.sound, propext}`，零 `UniversalKernel`） | `8` 定理 · `6` 定义 | `rg_subcritical_irrelevant_tendsto_zero`, `rg_critical_marginal_fixed_line`, `rg_supercritical_relevant_escapes`, `rg_willems_small_gain_vs_escape_trichotomy`, `rg_dv_averaging_to_minimax_axis`, `l2_fast_residual_decays_to_slow_manifold`, `l2_slow_macro_dynamics` |
| [`ContinuousTimeScaling.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/ContinuousTimeScaling.lean) | `L2`（Mathlib `⊆ {Classical.choice, Quot.sound, propext}`，零 `UniversalKernel`） | `18` 定理 · `11` 定义 | `ContSemigroup`, `dyadicTime`, `dyadic_nonneg_dense`, `contSemigroup_viability_iff_dyadic`, `continuous_additive_eq_linear`, `continuous_scaling_factor_unique_power_law`, `self_similar_observable_forced_power_law`, `cont_gronwall_to_discrete_rg_isomorphism`, `fbmCov_scale_self_similar`, `fbmCov_hurst_half_brownian`, `fbmCov_hurst_regime_sign`, `fbm_sub_ballistic_breaks_smoothness_wall`, `continuous_finite_horizon_cutoff_wall` |
| [`WaveParticleDecoherenceRG.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/WaveParticleDecoherenceRG.lean) | `L3`（Mathlib `⊆ {Classical.choice, Quot.sound, propext}`，零 `UniversalKernel`） | `13` 定理 · `6` 定义 | `qubit_wave_particle_tradeoff`, `ketPlus_wave_pole`, `ket0_particle_pole`, `dephaseChannel`, `dephaseChannel_obeys_baseDist_dpi`, `dephaseChannel_iter_visibility_tendsto_zero`, `dephaseChannel_fixes_particle_bias`, `pinch_is_rg_idempotent_fixed_point`, `quantum_to_classical_rg_axis_collapse` |
| [`ScaleRenormalization.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization.lean) | 根模块（`⊆ {Classical.choice, Quot.sound, propext}`, 零 `UniversalKernel`） | `11` 定理 · `5` 定义 | `UnifiedScaleRenormalizationLaw`, `unifiedWitness`, `unified_scale_renormalization_master_theorem`, `complete_time_scale_self_similarity_boundary_theorem`, `unified_rg_firewall1_finite_prefix_cannot_certify_eternal_self_similarity` (`[]`), `unified_rg_firewall2_not_entails_unrestricted`, `unified_rg_firewall2_cannot_entail_target`, `complete_time_scale_boundary_non_entails` |

---

## 4A. 时间尺度自相似完整边界（任务行 `RG2`）

任务行 `RG2` 在三个新增模块中以“充要刻画 + 精确反例不可得墙”闭合了原离散/有限时域缺口（根定理 `complete_time_scale_self_similarity_boundary_theorem`）：

| 原 `RG1` 缺口 | `RG2` 完整边界结果 | 模块与公理策略 | 核心机检定理 |
|---|---|---|---|
| 粗粒化步幅曾默认按线性序 `≤` 单调 | 乘法整除偏序 `(ℕ₊, ∣)` 严格保持 `ExactLifting`、`Gfp`、`AG EF` 与 `Becoming.LaxSim` 核；`ParityStrideWitness` 对一切偶步幅 `2 * m`（`m > 0`）封闭，但在 `k = 3` 及一切奇步幅 `2 * m + 1` 不存在任何宏观 `Gfp` 证书 | [`StrideDivisibilityBoundary.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/StrideDivisibilityBoundary.lean)（`L1` 仅 `Init`，**`0` 公理 `[]`**） | `rg_divisibility_preserves_exactLifting`, `rg_divisibility_preserves_gfp_viability`, `rg_divisibility_preserves_open_future`, `lax_divisibility_preserves_kernel`, `parity_even_stride_exactLifting`, `parity_odd_stride_no_macro_cert`, `stride_monotonicity_complete_boundary` |
| 单向 `ℕ` 尺度塔依赖固定底层 `0` | 双向 `ℤ` 尺度塔 `BilateralTower` 对任意 `m : ℤ, d : ℕ` 无条件给出相对平衡、耗散与落差上界；在 `OriginAligned` 下给出跨全 `ℤ` 的一致上界；缺对齐/红外上界时 `shiftBilateralTower` 证伪一切全局上界 `B : ℕ` | [`BilateralTower.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/BilateralTower.lean)（`L1` 仅 `Init`，**`0` 公理 `[]`**） | `BilateralTower.balances_coarser_bilateral`, `BilateralTower.dissipative_coarser_bilateral`, `BilateralTower.changes_within_relative`, `BilateralTower.origin_aligned_global_change_ceiling`, `unaligned_bilateral_no_global_ceiling`, `bilateral_tower_complete_boundary` |
| 仅限离散步：连续时间半群、幂律唯一性与光滑性墙开放 | `ContSemigroup` 与双向二进读数塔等价（闭集 `K` 上 `[0, ∞)` 存续 iff）；Cauchy/Lamperti 唯一幂律强制 `t ^ H * S 1`；连续 Grönwall `K ⋚ 0 ↔ exp(Kh) ⋚ 1` 同构；`fbmCov` 精确 `2H` 齐性与 `H = 1/2` 布朗边界及 `H < 1` 差商发散墙 `h^{2H}/h^2 → +∞`；连续有限前缀 `(0, T]` 截断墙 | [`ContinuousTimeScaling.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization/ScaleRenormalization/ContinuousTimeScaling.lean)（`L2` Mathlib `⊆ {Classical.choice, Quot.sound, propext}`） | `contSemigroup_viability_iff_dyadic`, `continuous_scaling_factor_unique_power_law`, `self_similar_observable_forced_power_law`, `cont_gronwall_to_discrete_rg_isomorphism`, `fbmCov_scale_self_similar`, `fbmCov_hurst_half_brownian`, `fbmCov_hurst_regime_sign`, `fbm_sub_ballistic_breaks_smoothness_wall`, `continuous_finite_horizon_cutoff_wall` |

**模型–世界边界与事实–价值边界（`Rule 2`、`验 ⊭`、`独 ⊭`）：**
- **模型–世界边界（`验 ⊭`）：** 无论离散前缀（`unified_rg_firewall1_finite_prefix_cannot_certify_eternal_self_similarity`）还是连续前缀 `(0, T]` 上的精确幂律（`continuous_finite_horizon_cutoff_wall`），永不能担保永恒自相似；真实物理、随机过程或神经网络中的参数识别遵守 `Rule 2`。
- **事实–价值边界（`独 ⊭`）：** 重整化与时间尺度不变律永不推出 `Becoming.Unrestricted`（`生生`）或任何存在反例参数的目标（`unified_rg_firewall2_not_entails_unrestricted`、`complete_time_scale_boundary_non_entails`）。`生生` 伦理方向（[`THEWAY.md`](../../../THEWAY.md)）公开站立在动力学之旁。
- **开放数学前沿：** 路径随机积分 / SPDE 全构作、连续时空量子场论重整化以及无穷维 Type II/III von Neumann 代数仍处于本离散、双向塔、连续半群与二阶矩协方差定理之外。

---

## 5. 本地可复现核验（`AGENTS.md` 规则 7：仅限本地）

```sh
cd experiments/integrated-correction/general-framework/generative-basis/lean/scale-renormalization
python3 -B -O check_scale_renormalization.py
python3 -B -O check_scale_renormalization.py --check-only
```
