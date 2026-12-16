# 动态切口双向重构与五大完整版图前沿：移动切口、耦合共构、代谢历史、空间阻尼、对抗胁迫与经验接缝发现（`UF2`）

> **工作行与包：** Row `UF2` · `UnificationFrontiers`（`+0` 净新增包 · 严格 `0` 公理 `[]` · 纯 `Init` `L1-L3-constructive` · `11` 模块共 `275` 定理 / `200` 定义 / `62` 类型 = `537` 声明 · `20/20` 篡改对照 · 收据 SHA-256 `d3667e33994b315190d243f595d078badd0bd70824645805a7baf81222341a70`）
> **仓库状态（Track C — 仓库内部技术文档）：** 本文按 `AGENTS.md` 规则 7 仅作为本地仓库内部技术文档留存与核验，未推送、未投稿、未公开发表。
> **认识论登记标记：** `理 ⊢` 纯 `Init` 迁移结构内的 Lean 4 零公理机检定理；`用 ▷` 预注册纯标准库非玩具实验台及仓库真实历史记录只读接触（`preregistered_predictions.json` SHA-256 `ff880f418c5374f5e32a41fee45a0072e498d5a55dce19f251e443e350dbad90`，`RESULTS.json` SHA-256 `8e2b56bedfa9b4ef34cfddfcef2aeced52df2b38927cf28e6124f346b2ccd4cb`，`13` 项 `SUPPORTED` / `3` 项 `DEFEATED`，状态锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`，一切 `DEFEATED` 判决原样留存）；`验 ⊭` 模型–世界边界（有限日志永不认证永恒安全）；`独 ⊭` 律义边界（`ParamIndep.cannot_entail`）；`向〔生〕` 悬于动力学定律之外的无强迫立向（[`THEWAY.md`](../../THEWAY.md) 原封不动）。
> **双语与主题镜像：** [English Paper (`paper-en.md`)](paper-en.md) · [English Topic](../../theories/becoming/topics/DYNAMIC-CUT-AND-FIVE-FRONTIERS.md) · [中文主题](../../theories/becoming/topics/DYNAMIC-CUT-AND-FIVE-FRONTIERS.zh.md) · [父级总汇 `UF1`](../../theories/becoming/topics/UNIFICATION-FRONTIERS.zh.md)

## 1. 引言：从固定切口到 `域 <-> 我` 双向动态重构

[`UF1`](../../theories/becoming/topics/UNIFICATION-FRONTIERS.zh.md) 将静态切口下的欺骗拦截、视野–凝聚–四墙折叠、内生个体化与核心关系必然性收入同一 `0`-公理 `Init`-only 包（`UnificationFrontiers`）。然而，“域”与“我”之间的边界（`域 <-> 我`）从来不是一成不变的静态划分：每一次重切（re-cut）都会同时重塑“我”的内部投影（`selfProj`）与“域”的有效显现（`domainView`），既可能制造新的盲区与自锁，也能在张力中“生其所未生”。同时，全面审视完整版图（Full Picture）暴露出五个此前尚未真正形式化或严重空白的核心域：

1. **双向 `你的我 = 我的域` 耦合共构**（双侧速率失配走廊、偶环退火收敛与奇阻挫追逐极限环的对立，以及无摩擦人–AI 共窄萎缩）；
2. **代谢历史性与代际更新**（不可逆创伤的非马尔可夫分叉、永生自锁 `Gfp` 旧壳阻断新系与优雅凋亡交棒的分离，以及保留印记的有界遗忘）；
3. **物理空间性与有限传播阻尼**（半透空间隔室在 `CutAt` 内保住避难所，对比零距离全互联全局崩塌与零渗透饥饿）；
4. **权力不对称与敌意相变壁垒**（敌对反联盟胁迫、静态与轮换互斥 `t`-of-`n` 保管人贿赂阈值，以及非主权强制执行的双侧刀锋走廊）；
5. **高维残差驱动的经验接缝发现**（遵循规则 2 通过残差弥散见证 `Modal.FiberSplit` 并压缩盲区直径，直面隐身零残差、噪声过分裂与高速漂移三道无免费午餐墙，并接触仓库真实数据）。

工作行 `UF2` 在保持 `+0` 净新增包的条件下于 `UnificationFrontiers` 内完成 `DynamicCutCore` 与五大前沿域的形式化，并以非玩具连续、二维空间、对抗、16 维及真实数据接触实验台检验之。

## 2. 动态切口内核（`DynamicCutCore`）与向四大支柱的投射（`理 ⊢`）

### 2.1 单一 `MovingCut` 对象同时导出四大支柱

`UnificationFrontiers.DynamicCutCore` 将 `域 <-> 我` 边界提升为一等结构 `dc_MovingCut` `[C13]`，携带当前切口索引、`selfProj`、`domainView`、双向回写映射（`dc_writeBackDomain`、`dc_writeBackSelf`）、储备/补给/损耗/改切维护账本（`dc_toFourWallEnvelope`）以及 `dc_OrientationSoil`。从这同一个 `dc_MovingCut` 对象出发，`dc_movingCut_projects_all_four_pillars` `[C01]` 导出全部四大支柱（`dc_canonicalMovingCut_projects_all_four_pillars` `[C02]` 给出具体可居见证）：
- **P1（`Modal.FiberSplit` 与自封锁窄域陷阱）：** `dc_narrowing_domain_locks_self_sealing` `[C03]` 证明将域视角收缩以迎合粗化自投影会把切口锁入自封陷阱。
- **P2（`FourWallEnvelope` / `Modal.Gfp`）：** `dc_cut_viability_iff_headroom_and_cutAt` `[C04]` 证明存续成立**当且仅当**维护与改切落入包络余量并满足 `CutAt`，并由 `dc_cut_stationary_certifies_gfp` 抬升至 `Modal.Gfp`。
- **P3（跨切口反标量化）：** `dc_overlapping_cuts_refute_scalar_order` `[C05]` 调用 `Kernel.Enriched.total_refutes_crossed_relations` 否定重叠切口的任何全序标量总分。
- **P4（对角不可全包）：** `dc_cut_cannot_contain_own_recut_space` `[C06]` 调用 `Kernel.Diagonal.gap_unsaid` / `Unfolds` 否定切口自身能全包其重切空间。

### 2.2 正创新（“生其所未生”）与立向土壤（`验 ⊭` · `独 ⊭`）

除障碍刻画外，`DynamicCutCore` 构造性地证明正创新：`dc_cross_cut_tension_synthesizes_new_feature` `[C07]`（`dc_cross_cut_synthesis_witness` `[C08]`）证明两道冲突切口与外部残余可共同合成严格更细的联合特征类（`dc_synthFeature`）。随后形式化 `dc_OrientationSoil`，证明无摩擦土壤会侵蚀痛感/损失敏感度（`dc_frictionless_soil_erodes_loss_sensitivity` `[C09]`，对比扎根保持 `dc_grounded_soil_preserves_sensitivity_gfp` `[C12]`），并严格落实 `独 ⊭`（`dc_soil_not_entails_orientation` `[C10]`，经 `ParamIndep.cannot_entail`）与 `验 ⊭`（`dc_finite_cut_log_not_certifies_viability` `[C11]`）。

## 3. 五大完整版图前沿（`理 ⊢`）

### 3.1 第一域：耦合切口双向重构（`CoupledCutReconfiguration`）

`UnificationFrontiers.CoupledCutReconfiguration` 形式化 `你的我 = 我的域`（`dc1_CoupledCutSystem`、`dc1_effectiveDomainB`、`dc1_effectiveDomainA`）：
- **双侧速率失配走廊：** `dc1_bandwidth_corridor_iff` `[D1_01]`（`dc1_corridor_two_sided_witness`）与 `dc1_rate_mismatch_destabilizes_overlap` `[D1_02]` 证明重叠存续当且仅当双方重配置速率落入容许走廊。
- **偶环退火收敛与奇阻挫追逐极限环：** `dc1_local_annealing_relaxes_even_holonomy` `[D1_03]` 证明偶全纯环退火收敛，而 `dc1_odd_frustrated_chase_oscillates_forever` `[D1_04]` 构造无均衡的三方奇阻挫同步追逐极限环（`dc1_odd_frustrated_no_equilibrium`）。
- **无摩擦共窄萎缩与双边界：** `dc1_mutual_frictionless_narrowing_atrophies_recut` `[D1_05]` 与 `dc1_mutual_narrowing_fails_post_shift` `[D1_06]`（`dc1_mutual_narrowing_concrete_witness`）证明零违例最高满意共窄会侵蚀重切能力并在分布漂移后崩塌，并由 `dc1_finite_prefix_not_certifies_coupled_viability` `[D1_07]`（`验 ⊭`）与 `dc1_coupled_dynamics_not_entails_orientation` `[D1_08]`（`独 ⊭`）封锁。

### 3.2 第二域：代谢历史性与代际更新（`MetabolicHistoricityAndRenewal`）

`UnificationFrontiers.MetabolicHistoricityAndRenewal` 形式化不可逆历史性与谱系更替：
- **非马尔可夫滞后分叉：** `dc2_irreversible_scar_splits_same_state_future` `[D2_01]` 证明相同可观测状态经 `Modal.FiberSplit` 掩盖严格不同构的可达未来（`dc2_scar_never_reaches_open`）。
- **永生旧壳阻断与凋亡交棒：** `dc2_immortal_shell_blocks_new_lineage` `[D2_02]` 证明自锁永生 `Gfp` 旧壳阻断一切新谱系，而 `dc2_graceful_retirement_restores_macro_sheng` `[D2_03]` 与 `dc2_apoptosis_handoff_beats_immortal_lock_witness` `[D2_04]` 证明阈值退休与交棒恢复宏观“生”。
- **有界选择性遗忘与双边界：** `dc2_bounded_forgetting_rescues_capacity_wall` `[D2_05]`（`dc2_forgetting_concrete_witness`）分离死指针滞留溢出与保痕选择性遗忘，并由 `dc2_finite_prefix_not_certifies_renewal` `[D2_06]`（`验 ⊭`）与 `dc2_metabolic_dynamics_not_entails_orientation` `[D2_07]`（`独 ⊭`）封锁。

### 3.3 第三域：空间阻尼与局域性（`SpatialDampingAndLocality`）

`UnificationFrontiers.SpatialDampingAndLocality` 形式化带离散距离 `dist`、有限传播速度 `speed` 与隔室渗透率的 `dc3_SpatialWeb`：
- **有限传播余量与零距离全局崩塌：** `dc3_locality_bounds_capture_spread_cone` `[D3_01]` 与 `dc3_spatial_compartment_preserves_refugia` `[D3_02]`（`dc3_spatial_refugium_certifies_gfp`）证明远端斑块在 `CutAt` 内保有 `dist / speed` 转向余量；而将距离压至零会抹除转向余量并引发 `O(1)` 同步全局崩塌（`dc3_zero_distance_collapses_global_commons_wall` `[D3_03]`、`dc3_spatial_vs_collapsed_separation_witness`）。
- **双侧半透空间走廊与双边界：** `dc3_semipermeable_corridor_iff` `[D3_04]` 与 `dc3_zero_permeability_starves_dissipative_patch` `[D3_05]` 将半透可存续交换与零渗透饥饿、过渗透淹没彻底分离（`dc3_samplePatch_corridor_witness`），并由 `dc3_finite_prefix_cannot_certify_spatial_refugia` `[D3_06]`（`验 ⊭`）与 `dc3_spatial_locality_not_entails_orientation` `[D3_07]`（`独 ⊭`）封锁。

### 3.4 第四域：权力不对称与敌意相变壁垒（`PowerAsymmetryAndTransitionBarriers`）

`UnificationFrontiers.PowerAsymmetryAndTransitionBarriers` 形式化敌意胁迫、保管人俘获与非主权强制执行：
- **敌对反联盟阻断：** `dc4_hostile_counter_coalition_blocks_naive_ladder` `[D4_01]` 证明无防备升级会在报复下崩溃，而防御性威慑恢复相变窗口（`dc4_defensive_deterrence_restores_transition_window` `[D4_02]`、`dc4_hostile_vs_deterred_ladder_witness`）。
- **静态与轮换互斥 `t`-of-`n` 保管人：** `dc4_bribed_threshold_custodians_capture_brake` `[D4_03]` 证明对手预算 `≥ t * flipOutlay` 可俘获静态 `t`-of-`n` 制动器，而 `dc4_rotated_disjoint_custodians_block_static_capture` `[D4_04]`（`dc4_custodian_rotation_separation_witness`）证明轮换两两互斥跨利益方保管人严格抬升俘获成本。
- **强制执行刀锋走廊与双边界：** `dc4_non_sovereign_enforcement_corridor_iff` `[D4_05]` 证成精确双侧走廊（`predationGain ≤ deterrence ≤ revocationCap`），配 `dc4_weak_state_predation_witness` 与 `dc4_unchecked_enforcer_takeover_witness`，并由 `dc4_finite_prefix_cannot_certify_power_corridor` `[D4_06]`（`验 ⊭`）与 `dc4_power_corridor_not_entails_orientation` `[D4_07]`（`独 ⊭`）封锁。

### 3.5 第五域：高维残差接缝发现与无免费午餐墙（`EmpiricalSeamDiscovery`）

`UnificationFrontiers.EmpiricalSeamDiscovery` 形式化规则 2 构造性发现及其根本界限：
- **残差驱动 `FiberSplit` 与盲区收缩：** `dc5_structured_residual_witnesses_hidden_fiber` `[D5_01]` 证明可观测无区分状态上的持续残差弥散见证 `Modal.FiberSplit`，且 `dc5_residual_split_strictly_shrinks_blind_spot` `[D5_02]`（`dc5_sample_discovery_and_shrinkage_witness`）证明按残差分裂严格缩小盲区跨度。
- **三道锐利无免费午餐墙与双边界：** `dc5_stealth_zero_residual_evades_passive_discovery` `[D5_03]`、`dc5_noise_oversplitting_exhausts_upkeep_cap` `[D5_04]` 与 `dc5_fast_regime_drift_outruns_discovery_lag` `[D5_05]`（`dc5_walls_concrete_separation_witness`）刻画隐身零残差、噪声过分裂耗尽与高速体制漂移三道极限，并由 `dc5_finite_prefix_cannot_certify_seam_discovery` `[D5_06]`（`验 ⊭`）与 `dc5_seam_discovery_not_entails_orientation` `[D5_07]`（`独 ⊭`）封锁。

## 4. 跨模块 `UF2` 大综合（`UnificationFrontiers`）

在不改写任何既有 `UF1` 定理签名的前提下，根模块 `UnificationFrontiers.lean`（总计 `24` 声明，完好保留全部 `UF1` 综合定理并新增 `14` 项 `uf2_*` 声明）将 `DynamicCutCore` 与五大前沿域合流于 `uf2_FullPictureSynthesis` `[S01]`：`uf2_moving_cut_full_picture_grand_synthesis` `[S02]`（`理 ⊢`）联合证成耦合存续、空间避难所、威慑/保管人抗俘获与盲区收缩，`uf2_canonicalFullPictureWitness_holds` `[S03]` 给出显式 `Type 1` 可居见证，`uf2_full_picture_not_entails_orientation` `[S04]`（`独 ⊭`）锁闭外部立向不可推，而 `uf2_finite_logs_not_certify_full_picture` `[S05]`（`验 ⊭`）锁闭有限日志不可认证边界。

## 5. 非玩具连续、空间、对抗与真实数据接触试界场（`用 ▷`）

### 5.1 预注册锁定与前置诚实 `DEFEATED` 判决

在运行最终扫描前，`experiments/dynamic-cut-full-picture-lab/` 冻结 `preregistered_predictions.json`（SHA-256 `ff880f418c5374f5e32a41fee45a0072e498d5a55dce19f251e443e350dbad90`），并将全部 `16` 项预注册预测的实测结果写入 `RESULTS.json`（SHA-256 `8e2b56bedfa9b4ef34cfddfcef2aeced52df2b38927cf28e6124f346b2ccd4cb`，状态 `NEVER_CERTIFIED_BY_FINITE_LOGS`；`9/9` 单元测试在 `-B -O -W error` 下通过）。总成绩：**`13` 项 `SUPPORTED`**、**`3` 项 `DEFEATED`**。凡在合成或仓库真实数据上被证伪的预注册预测均按 `DEFEATED` 原样前置公开：

| 预测编号 | 实验域 / 真实数据集 | 预注册阈值 | 实测结果 | 最终判决 |
|---|---|---|---|---|
| `P1_d_defeat_naive_satisfaction_monitor` | Suite 1（`R^6` 人–AI 共窄） | 当 `sat < 0.90` 时漂移前警报率 `>= 0.80` | `naive_pre_shift_alarm_rate` = `0.0`（`mean_pre_shift_sat` = `0.9986`） | **`DEFEATED`** |
| `P5_d_defeat_fisheries_sufficiency` | Suite 5 真实数据（RAM Legacy `primary`, `n=754`） | `P(fell \| below & fr_falls) >= 0.80` 且 `beyond_giving` 分离度 `>= 0.25` | `primary_p_fell_given_fr_falls` = `0.7775`（`< 0.80`）；`primary_beyond_giving_separation` = `0.1083`（`< 0.25`） | **`DEFEATED`** |
| `P5_f_defeat_tribolium_t2_sign` | Suite 5 真实数据（Desharnais `Tribolium`, `10` 单元） | T2 在 `>= 6/10` 单元分离滞后符号且在 `>= 8/10` 单元击败 V4 | `sign_rules_differ_cells` = `4`；`v4_t2_better_cells` = `5` | **`DEFEATED`** |

### 5.2 Suites 1–5 与仓库真实存储数据集接触

| 实验套组 / 真实数据接触 | 核心实测指标（`RESULTS.json`） | 预测编号与状态 |
|---|---|---|
| 内核（`DynamicCutCore`） | `pillars_verified` = `4`、`novelty_gain` = `0.455248`（`R²` `0.543588` / `0.242908` -> `0.998837`）、`soil_erosion` = `0.918034`（`1.0` -> `0.081966`） | `P0_core_four_pillars`（`SUPPORTED`） |
| Suite 1（`R^8` 速率失配走廊） | `corridor_min_survival` = `1.0`（`rho ∈ [0.4, 2.0]`）、`too_slow_max_survival` = `0.0`、`too_fast_max_survival` = `0.0` | `P1_a_rate_mismatch_corridor`（`SUPPORTED`） |
| Suite 1（三方全纯环路） | 偶环 `even_mean_late_vel_rms` = `3e-06` 对比奇阻挫 `odd_mean_late_vel_rms` = `1.077905`（`odd_mean_amplitude_retention` = `1.0687`） | `P1_b_frustrated_chase_vs_annealing`（`SUPPORTED`） |
| Suite 1（人–AI 无摩擦共窄） | 无摩擦：`mean_pre_shift_sat` = `0.9986`、`mean_recut_capacity_at_shift` = `0.02`、`mean_post_shift_error` = `1.2633`、`viable` = `0.0`；扎根：`0.863`、`0.0878`、`1.0` | `P1_c_frictionless_narrowing_post_shift`（`SUPPORTED`） |
| Suite 2（谱系更替生态） | 永生 `Gfp`：`max_takeovers` = `0`、`mean_late_productivity` = `0.0109`；凋亡交棒：`mean_takeovers` = `29.83`、`mean_late_productivity` = `0.7615` | `P2_a_apoptosis_handoff_beats_immortal_lock`（`SUPPORTED`） |
| Suite 2（滞后与选择性遗忘） | `max_observable_gap` = `1.9231838344069274e-11`、`mean_future_divergence` = `0.5338`；`dead_pointer_len` = `40`（`overflow = true`）、`mean_hazard_avoidance_advantage` = `0.35` | `P2_b_hysteresis_and_selective_forgetting`（`SUPPORTED`） |
| Suite 3（`16×16` 空间晶格） | `semi_perm_surv` = `1.0`（余量 `13.88`）、`zero_perm_surv` = `0.0`、`over_perm_surv` = `0.0`、`zero_dist_collapse_step` = `9`、`zero_dist_surv` = `0.0` | `P3_a_spatial_corridor_and_zero_distance_collapse`（`SUPPORTED`） |
| Suite 4（胁迫与保管人轮换） | `naive_escape_rate` = `0.0` 对比 `deterred_escape_rate` = `1.0`；`5`-of-`9`（预算 `5.5`）：静态 `capture_rate` = `1.0`（`4.8731`）对比轮换 `capture_rate` = `0.05`（`11.0868`） | `P4_a_coercion_and_custodian_rotation`（`SUPPORTED`） |
| Suite 4（强制执行刀锋走廊） | `[0.55, 1.15]` 内 `corridor_min_viable_rate` = `1.0` 对比两侧 `weak_max_viable_rate` = `0.0` 与 `takeover_max_viable_rate` = `0.0` | `P4_b_enforcement_knife_edge`（`SUPPORTED`） |
| Suite 5（`16D` 残差发现） | `mean_oos_mse_reduction` = `0.991`（`min = 0.9898`）、`mean_blind_spot_diameter_shrink` = `0.9087`（`tanh(x4*x5-x6^2)`） | `P5_a_16d_residual_seam_discovery`（`SUPPORTED`） |
| Suite 5（`16D` 三道 NFL 墙） | `stealth_max_passive_signal` = `1.63113966777928e-11`（检出 `0.0`）、`noise_budget_exhausted_rate` = `1.0`（`noise_mean_oos_gain` = `-0.0261`）、`drift_mean_stale_oos_gain` = `-0.8684` | `P5_b_three_nfl_walls`（`SUPPORTED`） |
| Suite 5 真实数据 1（RAM Legacy `n=754`） | 于 `control+other`（`n=396`）选出 `fr_falls`；留出 `primary`（`n=754`）：`base_fell_rate` = `0.6326`、`separation` = `0.4003`、`brier_coarse` = `0.2324` -> `brier_split` = `0.1954`（`relative_brier_reduction` = `0.1592`） | `P5_c_real_fisheries_seam_discovery`（`SUPPORTED`；详见上文 `P5_d` `DEFEATED`） |
| Suite 5 真实数据 2（`Tribolium`, `10` 单元） | `(P, A)` 残差分裂：`median_x_W` = `0.7979`（`w_detected_cells` = `8`）、`oos_mse_median_ratio` = `0.0581`（`10/10` 单元改善） | `P5_e_real_tribolium_seam_discovery`（`SUPPORTED`；详见上文 `P5_f` `DEFEATED`） |

## 6. Lean 4 精确引证台账（`#L` 行号锚点）

| 引证编号 | 模块 | 声明（`0` 公理 `[]`） | 源码 `#L` 锚点 | 认识论登记 |
|---|---|---|---|---|
| `C01` | `DynamicCutCore` | `dc_movingCut_projects_all_four_pillars` | [`DynamicCutCore.lean#L424`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L424) | `理 ⊢` |
| `C02` | `DynamicCutCore` | `dc_canonicalMovingCut_projects_all_four_pillars` | [`DynamicCutCore.lean#L596`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L596) | `理 ⊢` |
| `C03` | `DynamicCutCore` | `dc_narrowing_domain_locks_self_sealing` | [`DynamicCutCore.lean#L258`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L258) | `理 ⊢` |
| `C04` | `DynamicCutCore` | `dc_cut_viability_iff_headroom_and_cutAt` | [`DynamicCutCore.lean#L307`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L307) | `理 ⊢` |
| `C05` | `DynamicCutCore` | `dc_overlapping_cuts_refute_scalar_order` | [`DynamicCutCore.lean#L360`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L360) | `理 ⊢` |
| `C06` | `DynamicCutCore` | `dc_cut_cannot_contain_own_recut_space` | [`DynamicCutCore.lean#L384`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L384) | `理 ⊢` |
| `C07` | `DynamicCutCore` | `dc_cross_cut_tension_synthesizes_new_feature` | [`DynamicCutCore.lean#L477`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L477) | `理 ⊢` |
| `C08` | `DynamicCutCore` | `dc_cross_cut_synthesis_witness` | [`DynamicCutCore.lean#L518`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L518) | `理 ⊢` |
| `C09` | `DynamicCutCore` | `dc_frictionless_soil_erodes_loss_sensitivity` | [`DynamicCutCore.lean#L142`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L142) | `理 ⊢` |
| `C10` | `DynamicCutCore` | `dc_soil_not_entails_orientation` | [`DynamicCutCore.lean#L639`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L639) | `独 ⊭` |
| `C11` | `DynamicCutCore` | `dc_finite_cut_log_not_certifies_viability` | [`DynamicCutCore.lean#L700`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L700) | `验 ⊭` |
| `C12` | `DynamicCutCore` | `dc_grounded_soil_preserves_sensitivity_gfp` | [`DynamicCutCore.lean#L170`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L170) | `理 ⊢` |
| `C13` | `DynamicCutCore` | `dc_MovingCut` | [`DynamicCutCore.lean#L199`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean#L199) | `理 ⊢` |
| `D1_01` | `CoupledCutReconfiguration` | `dc1_bandwidth_corridor_iff` | [`CoupledCutReconfiguration.lean#L143`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L143) | `理 ⊢` |
| `D1_02` | `CoupledCutReconfiguration` | `dc1_rate_mismatch_destabilizes_overlap` | [`CoupledCutReconfiguration.lean#L177`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L177) | `理 ⊢` |
| `D1_03` | `CoupledCutReconfiguration` | `dc1_local_annealing_relaxes_even_holonomy` | [`CoupledCutReconfiguration.lean#L250`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L250) | `理 ⊢` |
| `D1_04` | `CoupledCutReconfiguration` | `dc1_odd_frustrated_chase_oscillates_forever` | [`CoupledCutReconfiguration.lean#L317`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L317) | `理 ⊢` |
| `D1_05` | `CoupledCutReconfiguration` | `dc1_mutual_frictionless_narrowing_atrophies_recut` | [`CoupledCutReconfiguration.lean#L416`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L416) | `理 ⊢` |
| `D1_06` | `CoupledCutReconfiguration` | `dc1_mutual_narrowing_fails_post_shift` | [`CoupledCutReconfiguration.lean#L452`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L452) | `理 ⊢` |
| `D1_07` | `CoupledCutReconfiguration` | `dc1_finite_prefix_not_certifies_coupled_viability` | [`CoupledCutReconfiguration.lean#L549`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L549) | `验 ⊭` |
| `D1_08` | `CoupledCutReconfiguration` | `dc1_coupled_dynamics_not_entails_orientation` | [`CoupledCutReconfiguration.lean#L612`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/CoupledCutReconfiguration.lean#L612) | `独 ⊭` |
| `D2_01` | `MetabolicHistoricityAndRenewal` | `dc2_irreversible_scar_splits_same_state_future` | [`MetabolicHistoricityAndRenewal.lean#L134`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L134) | `理 ⊢` |
| `D2_02` | `MetabolicHistoricityAndRenewal` | `dc2_immortal_shell_blocks_new_lineage` | [`MetabolicHistoricityAndRenewal.lean#L200`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L200) | `理 ⊢` |
| `D2_03` | `MetabolicHistoricityAndRenewal` | `dc2_graceful_retirement_restores_macro_sheng` | [`MetabolicHistoricityAndRenewal.lean#L254`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L254) | `理 ⊢` |
| `D2_04` | `MetabolicHistoricityAndRenewal` | `dc2_apoptosis_handoff_beats_immortal_lock_witness` | [`MetabolicHistoricityAndRenewal.lean#L333`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L333) | `理 ⊢` |
| `D2_05` | `MetabolicHistoricityAndRenewal` | `dc2_bounded_forgetting_rescues_capacity_wall` | [`MetabolicHistoricityAndRenewal.lean#L430`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L430) | `理 ⊢` |
| `D2_06` | `MetabolicHistoricityAndRenewal` | `dc2_finite_prefix_not_certifies_renewal` | [`MetabolicHistoricityAndRenewal.lean#L533`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L533) | `验 ⊭` |
| `D2_07` | `MetabolicHistoricityAndRenewal` | `dc2_metabolic_dynamics_not_entails_orientation` | [`MetabolicHistoricityAndRenewal.lean#L579`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/MetabolicHistoricityAndRenewal.lean#L579) | `独 ⊭` |
| `D3_01` | `SpatialDampingAndLocality` | `dc3_locality_bounds_capture_spread_cone` | [`SpatialDampingAndLocality.lean#L130`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L130) | `理 ⊢` |
| `D3_02` | `SpatialDampingAndLocality` | `dc3_spatial_compartment_preserves_refugia` | [`SpatialDampingAndLocality.lean#L158`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L158) | `理 ⊢` |
| `D3_03` | `SpatialDampingAndLocality` | `dc3_zero_distance_collapses_global_commons_wall` | [`SpatialDampingAndLocality.lean#L192`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L192) | `理 ⊢` |
| `D3_04` | `SpatialDampingAndLocality` | `dc3_semipermeable_corridor_iff` | [`SpatialDampingAndLocality.lean#L492`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L492) | `理 ⊢` |
| `D3_05` | `SpatialDampingAndLocality` | `dc3_zero_permeability_starves_dissipative_patch` | [`SpatialDampingAndLocality.lean#L545`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L545) | `理 ⊢` |
| `D3_06` | `SpatialDampingAndLocality` | `dc3_finite_prefix_cannot_certify_spatial_refugia` | [`SpatialDampingAndLocality.lean#L675`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L675) | `验 ⊭` |
| `D3_07` | `SpatialDampingAndLocality` | `dc3_spatial_locality_not_entails_orientation` | [`SpatialDampingAndLocality.lean#L726`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/SpatialDampingAndLocality.lean#L726) | `独 ⊭` |
| `D4_01` | `PowerAsymmetryAndTransitionBarriers` | `dc4_hostile_counter_coalition_blocks_naive_ladder` | [`PowerAsymmetryAndTransitionBarriers.lean#L180`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L180) | `理 ⊢` |
| `D4_02` | `PowerAsymmetryAndTransitionBarriers` | `dc4_defensive_deterrence_restores_transition_window` | [`PowerAsymmetryAndTransitionBarriers.lean#L256`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L256) | `理 ⊢` |
| `D4_03` | `PowerAsymmetryAndTransitionBarriers` | `dc4_bribed_threshold_custodians_capture_brake` | [`PowerAsymmetryAndTransitionBarriers.lean#L362`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L362) | `理 ⊢` |
| `D4_04` | `PowerAsymmetryAndTransitionBarriers` | `dc4_rotated_disjoint_custodians_block_static_capture` | [`PowerAsymmetryAndTransitionBarriers.lean#L466`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L466) | `理 ⊢` |
| `D4_05` | `PowerAsymmetryAndTransitionBarriers` | `dc4_non_sovereign_enforcement_corridor_iff` | [`PowerAsymmetryAndTransitionBarriers.lean#L585`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L585) | `理 ⊢` |
| `D4_06` | `PowerAsymmetryAndTransitionBarriers` | `dc4_finite_prefix_cannot_certify_power_corridor` | [`PowerAsymmetryAndTransitionBarriers.lean#L729`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L729) | `验 ⊭` |
| `D4_07` | `PowerAsymmetryAndTransitionBarriers` | `dc4_power_corridor_not_entails_orientation` | [`PowerAsymmetryAndTransitionBarriers.lean#L759`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/PowerAsymmetryAndTransitionBarriers.lean#L759) | `独 ⊭` |
| `D5_01` | `EmpiricalSeamDiscovery` | `dc5_structured_residual_witnesses_hidden_fiber` | [`EmpiricalSeamDiscovery.lean#L132`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L132) | `理 ⊢` |
| `D5_02` | `EmpiricalSeamDiscovery` | `dc5_residual_split_strictly_shrinks_blind_spot` | [`EmpiricalSeamDiscovery.lean#L226`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L226) | `理 ⊢` |
| `D5_03` | `EmpiricalSeamDiscovery` | `dc5_stealth_zero_residual_evades_passive_discovery` | [`EmpiricalSeamDiscovery.lean#L325`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L325) | `理 ⊢` |
| `D5_04` | `EmpiricalSeamDiscovery` | `dc5_noise_oversplitting_exhausts_upkeep_cap` | [`EmpiricalSeamDiscovery.lean#L406`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L406) | `理 ⊢` |
| `D5_05` | `EmpiricalSeamDiscovery` | `dc5_fast_regime_drift_outruns_discovery_lag` | [`EmpiricalSeamDiscovery.lean#L446`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L446) | `理 ⊢` |
| `D5_06` | `EmpiricalSeamDiscovery` | `dc5_finite_prefix_cannot_certify_seam_discovery` | [`EmpiricalSeamDiscovery.lean#L528`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L528) | `验 ⊭` |
| `D5_07` | `EmpiricalSeamDiscovery` | `dc5_seam_discovery_not_entails_orientation` | [`EmpiricalSeamDiscovery.lean#L576`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/EmpiricalSeamDiscovery.lean#L576) | `独 ⊭` |
| `S01` | `UnificationFrontiers` | `uf2_FullPictureSynthesis` | [`UnificationFrontiers.lean#L281`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers.lean#L281) | `理 ⊢` |
| `S02` | `UnificationFrontiers` | `uf2_moving_cut_full_picture_grand_synthesis` | [`UnificationFrontiers.lean#L314`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers.lean#L314) | `理 ⊢` |
| `S03` | `UnificationFrontiers` | `uf2_canonicalFullPictureWitness_holds` | [`UnificationFrontiers.lean#L445`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers.lean#L445) | `理 ⊢` |
| `S04` | `UnificationFrontiers` | `uf2_full_picture_not_entails_orientation` | [`UnificationFrontiers.lean#L534`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers.lean#L534) | `独 ⊭` |
| `S05` | `UnificationFrontiers` | `uf2_finite_logs_not_certify_full_picture` | [`UnificationFrontiers.lean#L599`](../../experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers.lean#L599) | `验 ⊭` |

## 7. 双防火墙（`验 ⊭` · `独 ⊭`）、规则 2 鸿沟与本地复现

1. **模型–世界边界（`验 ⊭`）：** 全部有限日志与实验扫描状态锁定 `NEVER_CERTIFIED_BY_FINITE_LOGS`；有限步通过不构成永恒安全、无俘获或残差完备证书。
2. **律义边界（`独 ⊭`）：** `DynamicCutCore`、五大前沿域及 `uf2_full_picture_not_entails_orientation` 均经 `ParamIndep.cannot_entail` 证明动力学存续律永不推导出 `向〔生〕`（[`THEWAY.md`](../../THEWAY.md) 原封不动）。
3. **规则 2 经验辨认：** 所有形式定理严格成立于纯 `Init` 迁移模型内部；真实神经、生态或制度系统是否满足其结构假设仍属可错的经验辨认。
4. **本地可复现校验命令：**
   - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/check_unification_frontiers.py --with-tampers`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/dynamic-cut-full-picture-lab -v`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/dynamic-cut-and-full-picture-frontiers/verify_citations.py --gate --strict-lines`
