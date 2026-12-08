# 深度形式化闭合：第 6 项、第 7 项、`freeTailRule` 与 `08-METHOD.md §8` 经典对标（`DFC1`）

[形式内核](../KERNEL.zh.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [开放项排序](../chapters/08-METHOD.md#open-items-ranked) · [检验总账](../../../TESTS.md) · [English](DEEP-FORMAL-CLOSURES.md) · **中文**

*看板条目 `DFC1` · 2026 年 12 月 8 日（`Seeing the Way / 见道`：`理 ⊢ · 验 ⊭ · 独 ⊭`）。*
*校验状态：**全部 8 个 Lean 包（`1` 个纯 `Init` 零公理包 + `7` 个 Mathlib 外围包）均已在 Lean `v4.30.0-rc2` 下机器核验通过（`0` 警告、`0` 自定义公理、`--with-tampers` 全检通过）；Wave 1 已合入本地 `main`（`HC-TRAIN-176`），Wave 2 已在 `antigravity/dfc1-wave2-20261208` 核验完成。***

> **工作树与热点隔离说明：** 严格遵守规则 6 与规则 7，DFC1 全部工作仅在本地分支 `theories-fork-20261208-1757-03bd62de` 上完成，零远端推送、零付费算力、零触碰 `HOTSPOT_GENERATED` 文件、核心 `Becoming/`、`CausalFlowPhysics/`、`lakefile.toml`、`periphery-manifest.json`、`living-lenses.json` 与 `08-METHOD.md`（留待合并列车 / `HC1` 统一落地）。

---

## 一、闭合范围、认识论架构与双不推边界

[`08-METHOD.md`](../chapters/08-METHOD.md#open-items-ranked) 与 [Ren 于 12 月 8 日的原始提问](../../../sources/15-codex-theory-conversations/2026-12-08-dfc1-deep-formal-closures.md) 指出了核心形式体系与经典数学、科学对标之间的剩余深层缺口：

1. **第 6 项（准静态 Landauer 擦除之外的物理最小能量损耗下界）：** 从有限时间动力学与有限热浴推出严格正的物理耗散下界，并精确刻画准静态极限下该下界为何归零。
2. **第 7 项（`SLB3` 一般深度非凸网络隐式偏置）：** 从线性/对角模型推进到一般 `L`-齐次深度网络（Lyu–Li KKT 方向性间隔单调性）、深度线性网络层间平衡守恒与模式指数分离、零损失流形曲率漂移，以及与非耦合分布外（OOD）谓词之间的 `FiberSplit` 盲区壁垒。
3. **超越有限列表与 Dedekind 无穷枚举的 `freeTailRule`：** 以 Mathlib 的 `Ultrafilter.exists_le Filter.cofinite` 严格证出 `C` 上存在非常数尾部泛函与 `Infinite C` 的充要等价。
4. **`08-METHOD.md §8` 八项经典基准缺口：** Gold/Angluin 极限可识别性、Commoner 自由选择 Petri 网活性、连续测度 Poincaré 回归与 Kac 返回时间、Blackwell 噪声实验等价性、Pearl do-calculus 与前门识别、不可约 Perron 矩阵特征多项式单根（`rootMultiplicity r = 1`）、基于 APS 自生成的通用 `n` 人 Folk 定理，以及连续时间 LaSalle 不变集原理与 Yoshizawa 逆 Lyapunov 定理。

全部八个包严格贯彻四层认识论纪律：

- **公理层级分明（纯 `Init` 零公理 vs. Mathlib 外围）：** 符号与组合基准（`GoldAngluinIdentification`、`FreeChoicePetriLiveness`）置于 [`MetamathematicalMinimalBasis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis.lean) 内，保持纯 `Init`、`0` 公理（`[]`，零 `propext`、零 `Classical.choice`、零 `Quot.sound`）。其余分析、测度论、凸几何、矩阵谱与动力系统闭合置于 7 个 Mathlib 外围包中，仅使用 Lean 三条标准公理（`[propext, Classical.choice, Quot.sound]`）。
- **锐利反例与不可能壁垒（`Wall`）：** 每条正面定理均配具名反例，证明一旦放宽前提即刻失效（准静态极限归零、非凸 KKT 驻点严格次优于全局最大间隔、非耦合 OOD `FiberSplit`、非自由选择网死锁、无穷测度平移不回归、可约单位阵重根、直接边破坏前门公式、低折现囚徒困境失败、非紧致轨道逃逸）。
- **模世之界（`验 ⊭`）：** 有限通过前缀或有限观测序列永不认证永恒或渐近安全性质（`Becoming.Kernel.Modal.agree_refutes_closed_cert`）。
- **律义之界（`独 ⊭`）：** 纯描述性规律（热力学、学习理论、统计、因果、矩阵谱、博弈或动力系统定律）永不蕴含规范取向或评价准则（`Becoming.Kernel.Modal.ParamIndep`）。
- **经验开放性（规则 2）：** Lean 核验仅证明形式前提至结论的逻辑必然性；现实物理、生物、神经或社会系统是否满足这些前提，依然开放待前瞻实证检验（规则 2）。

---

## 二、八包形式化闭合总览

| # | 所属包与模块 | 公理层级 | 闭合目标 / `§8` 基准 | 核验计数 | 核心正面定理（`Proved`） | 锐利壁垒与反例（`Wall`） |
|---|---|---|---|---|---|---|
| 1 | [`MetamathematicalMinimalBasis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis.lean)：`GoldAngluinIdentification`、`FreeChoicePetriLiveness` | **L1 纯 `Init`（`0` 公理 `[]`）** | `§8`：Gold (1967)、Angluin (1980)、Commoner / Hack (1972) 自由选择 Petri 网活性 | **`631` 定理 / `1,632` 声明**（`2,558` 环境常量；`GoldAngluinIdentification` `61` 定理/`109` 定义，`FreeChoicePetriLiveness` `35` 定理/`63` 定义，根模块 `33` 定理/`25` 定义；SHA-256 `3777509f80018f86`） | `gold_superfinite_not_identifiable_under_mp`、`angluin_tell_tale_of_locking_sequence`、`angluin_tell_tale_sufficient`、`gold_angluin_synthesis`、`commoner_siphon_trap_deadlock_free`、`commoner_free_choice_live`、`commoner_liveness_synthesis` | `gold_locking_sequence_impossible`、`commoner_non_free_choice_deadlock_wall`、`commoner_untrapped_siphon_deadlock_wall`、`验 ⊭` / `独 ⊭` |
| 2 | [`InfiniteDimOperational`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational.lean)：`FiniteTimeDissipationAndLandauer`、`PoincareKacAndUltrafilterTail` | **L2 Mathlib**（`propext`、`Classical.choice`、`Quot.sound`） | **第 6 项**（TSL + 有限浴 Landauer）、**`freeTailRule`**、`§8`：Poincaré–Kac (1947) | **`159` 定理 / `223` 声明**（`563` 环境常量；`FiniteTimeDissipationAndLandauer` `12` 定理/`18` 声明，`PoincareKacAndUltrafilterTail` `19` 定理/`23` 声明；SHA-256 `05fc196d6aeec355`） | `tsl_one_step_tv_bound`、`tsl_multi_step_bound`、`tsl_yields_positive_floor_and_stock_bound`、`finiteBath_pinsker_kl_lower`、`finiteBath_landauer_strict_deficit`、`poincare_recurrence_ae`、`kac_ergodic_return_time_eq_univ`、`ultrafilterTail_nonconstant_iff_infinite` | `tsl_quasistatic_limit_vanishes_wall`、`poincare_infinite_measure_shift_wall`、`ultrafilterTail_finite_forces_constant` |
| 3 | [`StatisticalLearningBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean)（`SLB3`）：`HomogeneousKKTImplicitBias`、`DeepMatrixBalanceAndRank`、`ManifoldFlatnessDriftAndFiberWall` | **L2 Mathlib** | **第 7 项**：深度非凸隐式偏置 | **`215` 定理 / `336` 声明**（`767` 环境常量；`SLB3` 新三模块：`11/23`、`7/12`、`6/18` = `24` 定理/`53` 声明；SHA-256 `f8ab3673b8f51138`） | `lyuLi_euler_homogeneous_identity`、`lyuLi_normalized_margin_deriv_nonneg`、`lyuLi_aligned_direction_satisfies_kkt`、`deepMat_layer_balance_conserved`、`deepMat_depth2_mode_exponential_separation`、`manifoldDrift_expected_sharpness_decreases` | `lyuLi_nonconvex_kkt_not_global_max_margin_wall`、`manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`、`manifoldDrift_uncoupled_ood_fiber_witness` |
| 4 | [`ObservationalChannels`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels.lean)：`BlackwellEquivalence` | **L2 Mathlib** | `§8`：Blackwell (1953) 噪声实验等价性 | **`85` 定理 / `149` 声明**（`321` 环境常量；`BlackwellEquivalence` `10` 定理/`20` 声明；SHA-256 `dc7670c3cfc0b0ab`） | `blackwell_garbling_implies_dominates`、`blackwell_dominates_implies_garbling`、`blackwell_equivalence_iff` | `blackwell_incomparable_experiments_wall` |
| 5 | [`ProbabilityClosure`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/ProbabilityClosure.lean)：`CausalDoCalculus` | **L1 零公理（`CausalCore`）+ L2 Mathlib** | `§8`：Pearl (2000) do-calculus 与前门准则 | **`144` 定理 / `158` 定义**（`302` 声明，`581` 环境常量；`CausalDoCalculus` `63` 定理/`61` 定义；SHA-256 `1d5b6e7629573e1f`） | `frontdoor_identifies_doDist`、`doCalc_rule1_sound`、`doCalc_rule2_sound`、`doCalc_rule3_sound`、`dag_dSep_implies_moralSep` | `frontdoor_direct_effect_breaks_formula_wall` |
| 6 | [`Representation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation.lean)：`PerronIrreducible`（原位扩展） | **L2 Mathlib** | `§8`：Perron–Frobenius 特征多项式单根 | **`217` 定理 / `243` 声明**（`437` 环境常量；`PerronIrreducible` `57` 定理/`62` 声明；SHA-256 `adc29bfc78ec372d`） | `perron_charpoly_simple_root`、`perron_charpoly_simple_root_of_eigen` | `perron_reducible_double_root_wall` |
| 7 | [`ConstructiveSynthesis`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean)：`GeneralFolkTheorem` | **L2 Mathlib** | `§8`：Fudenberg–Maskin (1986) 通用 Folk 定理 | **`469` 定理 / `709` 声明**（`1,624` 环境常量，共 `27` 模块；`GeneralFolkTheorem` `27` 定理/`41` 声明；SHA-256 `e04ecc6523c3c1c7`） | `folk_fudenberg_maskin_self_generating`、`folk_fudenberg_maskin_ppe` | `folk_low_discount_impossible_wall` |
| 8 | [`RealDynamics`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics.lean)：`ContinuousLyapunovLaSalle` | **L2 Mathlib** | `§8`：LaSalle 不变集与逆 Lyapunov 定理 | **`81` 定理 / `114` 声明**（`279` 环境常量；`ContinuousLyapunovLaSalle` `6` 定理/`12` 声明；SHA-256 `a50421617b0cf5d7`） | `lasalle_omega_limit_invariant_const_level`、`converseLyap_exponential_stability` | `lasalle_noncompact_escape_wall` |

---

## 三、八大方向的形式化构造与反例边界

### 3.1 Gold–Angluin 极限识别与自由选择 Petri 网活性（`MetamathematicalMinimalBasis`，纯 `Init` 零公理）

*核验回执（[`metamathematical-minimal-basis-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/metamathematical-minimal-basis-verification.json)，SHA-256 `3777509f80018f860dfd8b9ed6a51d2fd19b7ddb1797821d9f273df638f59543`）：全包共 `631` 条自作者定理、`1,632` 条自作者声明、`2,558` 个环境常量，`authored_axioms: []`、`compiler_helpers_with_axioms: {}`、`0` 警告、`--with-tampers` 全检通过。*

- **Gold (1967) 与 Angluin (1980) 正文本极限识别**（[`GoldAngluinIdentification.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis/GoldAngluinIdentification.lean)，`61` 条定理、`109` 个定义/类型、`269` 个环境常量、`[]` 公理）：
  - *零公理构造底座：* 通过三角配对/解码（`pairCode`、`unpairIter`）编码 `List (Option Nat)` 有限前缀，并用 `Acc` 良基递归构造无界搜索 `findFirstBool`，在零选择公理下直接返回 `{ n : Nat // f n = true }`。
  - *Gold 不可识别定理：* 在纯 `Init` 内无额外假设证出 `gold_locking_sequence_impossible`（覆盖所有有限语言的超有限族对全语言 `L_all` 不存在锁定序列）；在 Markov 原理（`MP`）与可判定假设相等前提下，`gold_superfinite_not_identifiable_under_mp` 构造性对角化出使任意学习器无限次改写猜测的 `L_all` 正文本。
  - *Angluin Tell-Tale 充要刻画：* `angluin_tell_tale_of_locking_sequence` 从锁定序列抽取有限 tell-tale 子集 `T ⊆ C i` 以排除一切严格子语言；反之，若可判定枚举类配备有限 tell-tale 预言机 `tt`，`angluin_tell_tale_sufficient` 证明枚举学习器 `angluinLearner` 在 `MetaEM`（`0` Lean 公理）下对每个语言均在极限中收敛。
  - *双不推边界与统合定理：* `gold_prefix_twin_cannot_certify_limit`（`验 ⊭`）、`gold_evaluative_non_entails`（`独 ⊭`）与 `gold_angluin_synthesis`。
- **Commoner 自由选择 Petri 网活性定理**（[`FreeChoicePetriLiveness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/metamathematical-minimal-basis/MetamathematicalMinimalBasis/FreeChoicePetriLiveness.lean)，`35` 条定理、`63` 个定义/类型、`184` 个环境常量、`[]` 公理）：
  - *多库所虹吸（Siphon）与陷阱（Trap）不变量：* 将单库所 `Becoming.PlaceTransitionNets.siphon_empty` 推广到任意有限普通 Petri 网 `OrdPetriNet P T` 的多库所虹吸与陷阱（`commoner_empty_siphon_stays_empty`、`commoner_marked_trap_stays_marked`），并在 `0` 额外假设下证出无死锁定理 `commoner_siphon_trap_deadlock_free`。
  - *Commoner 活性定理：* 纯 `Init` 组合核心 `commoner_free_choice_no_dead_at_maximal` 证明在满足 `SiphonTrapCond` 的自由选择网中，任何具有极大死变迁集的可达标识均不存在死变迁；`commoner_free_choice_live` 在 `MetaEM`（`0` Lean 公理）下证出全网从 `M₀` 出发恒活跃。
  - *锐利壁垒、双不推与统合定理：* `commoner_non_free_choice_deadlock_wall` 构造满足 `SiphonTrapCond` 却仍含永久死变迁的 2 库所 3 变迁非自由选择反例；`commoner_untrapped_siphon_deadlock_wall` 构造缺失陷阱保护后一步死锁的反例；`commoner_prefix_twin_cannot_certify_liveness`（`验 ⊭`）、`commoner_evaluative_non_entails`（`独 ⊭`）与 `commoner_liveness_synthesis`。

### 3.2 第 6 项：有限时间 TSL、有限热浴 Landauer 亏损与 Poincaré–Kac / `freeTailRule`（`InfiniteDimOperational`）

*核验回执（[`infinite-dim-operational-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/infinite-dim-operational-verification.json)，SHA-256 `05fc196d6aeec35540adfa01e554460f72c57929cfac78c2822b4b9dce285312`）：全包共 `159` 条定理、`223` 条声明、`563` 个环境常量（`6` 个子模块 + 纯导入根模块），仅标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告，`--with-tampers`（`14` 项篡改测试）全部通过。*

- **有限时间热力学速度极限与有限浴 Landauer 亏损**（[`FiniteTimeDissipationAndLandauer.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational/FiniteTimeDissipationAndLandauer.lean)，`12` 条定理、`18` 条声明、`63` 个环境常量）：
  - *离散有限时间 TSL：* 由对数平均通量不等式（`tsl_log_mean_flux_ineq`：`2 * (a - b)^2 / (a + b) ≤ (a - b) * Real.log (a / b)`）推出单步界（`tsl_one_step_tv_bound`：`stepEntropyProd J * stepActivity J ≥ 2 * (stepTV J)^2`）与多步界（`tsl_multi_step_bound`：`∑ t, stepEntropyProd (J t) ≥ 2 * (tvDist p₀ p_τ)^2 / (τ * A_max)`）。
  - *内核脊柱桥接（`ExergyWillemsBridge`）：* `tsl_yields_positive_floor_and_stock_bound` 推出严格正的均匀耗散下界 `T₀ * (2 * δ^2 / A_max)`，满足 `DestroysAtLeast` 并接入 `ExergyWillemsBridge.exergyStoresToCyclicNetwork`。
  - *有限热浴严格亏损：* `finiteBath_pinsker_kl_lower`（`(1/4) * (∑ |ρ' i - ω i|)^2 ≤ ∑ ρ' i * log(ρ' i / ω i)`）与 `finiteBath_landauer_strict_deficit` 证明只要交互后热浴边缘分布偏离平衡态（`ρ' ≠ ω`），必产生严格高于 `T₀ * ΔS_sys` 的额外热耗散。
  - *准静态退化壁垒：* `tsl_quasistatic_limit_vanishes_wall` 证明 `τ → ∞` 时 `2 * δ^2 / (τ * A_max) → 0`，精确解释为何脱离有限时间/有限浴前提时，`ExergyWillemsBridge.landauer_reversible_erasure_wall` 不强制 `Flow.Dissipative`。
- **测度论 Poincaré 回归、Kac 平均返回时间与 `freeTailRule`**（[`PoincareKacAndUltrafilterTail.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/infinite-dim-operational/InfiniteDimOperational/PoincareKacAndUltrafilterTail.lean)，`19` 条定理、`23` 条声明、`62` 个环境常量）：
  - *Poincaré 与 Kac（`§8`）：* `poincare_recurrence_ae` 由 `MeasurePreserving.conservative` 证出几乎处处回归；`kac_return_time_sum_eq_swept`、`kac_return_time_le_univ` 与 `kac_ergodic_return_time_eq_univ` 证出各态历经有限测度下的 Kac 返回时间恒等式 `∑' n, n * μ(A_n) = μ(univ)`；`poincare_infinite_measure_shift_wall` 以 `ℤ` 上计数测度的平移 `T z = z + 1` 给出无穷测度下 `A = {0}` 永不返回的反例。
  - *`freeTailRule` 超滤子等价定理：* 定义 `ChangedByNoSingle C f`，通过 `Ultrafilter.exists_le Filter.cofinite` 证出 `ultrafilterTail_finite_forces_constant` 与 `ultrafilterTail_nonconstant_iff_infinite`（`C → Bool` 上存在非常数尾部泛函当且仅当 `Infinite C`）。

### 3.3 第 7 项（`SLB3`）：深度齐次网络 KKT 隐式偏置、矩阵平衡与流形平坦漂移（`StatisticalLearningBounds`）

*核验回执（[`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json)，SHA-256 `f8ab3673b8f51138460f28dcf8871ddad221278c933906a71646130994be89d3`）：全包共 `215` 条定理、`336` 条声明、`767` 个环境常量（`10` 个既有模块 + `3` 个 `SLB3` 新模块），仅标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告，`--with-tampers`（`24` 项篡改测试）全部通过。*

- **齐次深度网络 KKT 隐式偏置**（[`HomogeneousKKTImplicitBias.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/HomogeneousKKTImplicitBias.lean)，`11` 条定理、`23` 条声明、`61` 个环境常量）：
  - 证出正 `L`-齐次模型的 Euler 恒等式（`lyuLi_euler_homogeneous_identity`）、指数损失梯度流下归一化间隔导数非负（`lyuLi_normalized_margin_deriv_nonneg`），以及对齐方向极限点满足最小范数间隔问题完整 KKT 条件（`lyuLi_aligned_direction_satisfies_kkt`）。
  - *非凸次优壁垒：* `lyuLi_nonconvex_kkt_not_global_max_margin_wall` 构造 `2`-齐次显式反例，证明 KKT 驻点可严格次优于全局最小范数可行解。
- **深度线性矩阵平衡守恒与模式指数分离**（[`DeepMatrixBalanceAndRank.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/DeepMatrixBalanceAndRank.lean)，`7` 条定理、`12` 条声明、`37` 个环境常量）：
  - 证出深度线性梯度流下层间不平衡张量导数为零且全程守恒（`deepMat_layer_balance_deriv_zero`、`deepMat_layer_balance_conserved`），以及深层 `2` 逻辑斯蒂奇异模式随奇异值 `s₁ > s₂ > 0` 呈指数分离（`deepMat_depth2_mode_exponential_separation`）。
- **零损失流形平坦漂移与非耦合纤维盲区**（[`ManifoldFlatnessDriftAndFiberWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/ManifoldFlatnessDriftAndFiberWall.lean)，`6` 条定理、`18` 条声明、`72` 个环境常量）：
  - 证出对称零均值标签噪声在零损失流形上沿 `-∇_M Tr(H)` 降低期望 Hessian 迹锐度（`manifoldDrift_expected_sharpness_decreases`）。
  - *`FiberSplit` 盲区壁垒：* 复用 `Becoming.Kernel.Modal.FiberSplit`，`manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`（及具名见证 `manifoldDrift_uncoupled_ood_fiber_witness`）证明任何仅依赖训练流形可观测量的隐式偏置选择器，均无法区分在非耦合分布外（OOD）谓词上分裂的参数状态对。

### 3.4 Blackwell 噪声实验等价性（`ObservationalChannels`）

*核验回执（[`observational-channels-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/observational-channels-verification.json)，SHA-256 `dc7670c3cfc0b0ab789533e40317eb3e980c6ce4f2ddb12b12282f75d9812b`）：全包共 `85` 条定理、`149` 条声明、`321` 个环境常量（`4` 个子模块 + 纯导入根模块），仅标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告，`--with-tampers`（`3` 项篡改测试）全部通过。*

- [`BlackwellEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-channels/ObservationalChannels/BlackwellEquivalence.lean)（`10` 条定理、`20` 条声明、`48` 个环境常量）：
  - `blackwell_garbling_implies_dominates`：若 `Q = P * K` 为马尔可夫加噪（garbling），则对一切有限决策空间 `A` 与效用函数 `u : Θ → A → ℝ` 恒有 `BlackwellDominates P Q`。
  - `blackwell_dominates_implies_garbling` 与 `blackwell_equivalence_iff`：利用 `(Θ × Z) → ℝ` 中加噪象集 `{ P * K | K Markov }` 的紧凸性（`blackwell_garblingSet_compact`、`blackwell_garblingSet_convex`）与 `geometric_hahn_banach_compact_closed`，在 `Q` 非加噪时构造出打破 `BlackwellDominates P Q` 的分离决策问题。
  - *不可比反例壁垒：* `blackwell_incomparable_experiments_wall` 显式给出两个彼此既非加噪亦互不支配的有限信道。

### 3.5 Pearl Do-Calculus 与前门识别准则（`ProbabilityClosure`）

*核验回执（[`probability-closure-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/probability-closure-verification.json)，SHA-256 `1d5b6e7629573e1fb7f63c2bb193e014c3da0e4023b0f7829ae318f212974bf2`）：全包 `6` 个模块共 `144` 条自作者定理（其中 `CausalCore` 含 `15` 条 L1 零公理定理 + `129` 条 L2 标准公理定理）、`158` 个自作者定义/类型（`302` 条声明）、`581` 个环境常量，零自定义公理，`0` 警告，`--with-tampers`（`9` 项篡改测试）全部通过。*

- [`CausalDoCalculus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-closure/ProbabilityClosure/CausalDoCalculus.lean)（`63` 条定理、`61` 个定义/类型、`282` 个环境常量）：
  - 形式化拓扑有序有限有向无环图（`TopoDAG n`）、结构马尔可夫模型（`FinDAGSCM n V`）、入边/出边图截断（`dagMutilateIn`、`dagMutilateOut`）、观测分布 `dagObsDist`、干预分布 `dagDoDist`、`d`-分离（`dagDSep`）与道德图分离定理（`dag_dSep_implies_moralSep`、`dag_dSep_factor`）。
  - 证出四变量 `frontdoorDAG` `(U, X, M, Y)` 不可观测混杂前门识别公式 `frontdoor_identifies_doDist`，以及 Pearl do-calculus 三条核心规则在截断图语义下的可靠性定理（`doCalc_rule1_sound`、`doCalc_rule2_sound`、`doCalc_rule3_sound`）。
  - *反例壁垒：* `frontdoor_direct_effect_breaks_formula_wall` 构造含直接边 `X → Y` 的四变量结构因果模型 `frontdoorDirectWitnessSCM`，证明前门公式即刻失效。

### 3.6 不可约 Perron 特征多项式单根（`Representation`）

*核验回执（[`representation-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/representation-verification.json)，SHA-256 `adc29bfc78ec372dcacb59b92faa9469fe5e3f1a05c5198dbe26ac032ed69896`）：全包共 `217` 条定理、`243` 条声明、`437` 个环境常量（共 `5` 个模块），仅标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告，`--with-tampers`（`10` 项篡改测试）全部通过。*

- [`PerronIrreducible.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/representation/Representation/PerronIrreducible.lean)（`57` 条定理、`62` 条声明、`116` 个环境常量）：
  - 在既有模块内直接扩展 `perron_charpoly_simple_root` 与 `perron_charpoly_simple_root_of_eigen`：对任意有限非空不可约非负实矩阵 `M`，证明其在复化线性映射 `Matrix.toLin' (M.map (algebraMap ℝ ℂ))` 下于 Perron 根 `ρ = rate (step M) > 0` 处的极大广义特征子空间恰好为正 Perron 特征向量张成的一维子空间（`finrank = 1`），经 `LinearMap.finrank_maxGenEigenspace_eq` 证得代数重数 `M.charpoly.rootMultiplicity ρ = 1`。
  - *反例壁垒：* `perron_reducible_double_root_wall` 证明可约矩阵 `(1 : Matrix (Fin 2) (Fin 2) ℝ)` 在 `1` 处重数为 `2 ≠ 1`。

### 3.7 基于 APS 自生成的通用 `n` 人 Folk 定理（`ConstructiveSynthesis`）

*核验回执（[`constructive-synthesis-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/constructive-synthesis-verification.json)，SHA-256 `e04ecc6523c3c1c7385d9dd3bf27bae82f40bd0d56f807477dfc8bc50b74bf05`）：全包共 `469` 条定理、`709` 条声明、`1,624` 个环境常量（`27` 个模块），仅标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告，`--with-tampers`（`17` 项篡改测试）全部通过。*

- [`GeneralFolkTheorem.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/GeneralFolkTheorem.lean)（`27` 条定理、`41` 条声明、`121` 个环境常量）：
  - 直接衔接 `ConstructiveSynthesis.APSSelfGeneration` 的 `apsOp` 与 `aps_self_generation_extracts_ppe`。
  - `folk_fudenberg_maskin_self_generating` 与 `folk_fudenberg_maskin_ppe` 证明在满维条件（`folk_FullDimSpec`）下，由 `folk_vStarVec`、`folk_carrotVec` 与 `folk_stickStep` 构造的有限 `n` 人“胡萝卜加大棒”轮廓集合 `folk_stickCarrotSet` 在折现因子 `δ` 足够接近 `1` 时满足自生成条件 `⊆ apsOp G δ W`，从而提取支撑 `v*` 的完美公共均衡（PPE）。
  - *反例壁垒：* `folk_low_discount_impossible_wall` 证出低 `δ` 两人囚徒困境下合作不可维持。

### 3.8 连续时间 LaSalle 不变集与逆 Lyapunov 定理（`RealDynamics`）

*核验回执（[`real-dynamics-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/real-dynamics-verification.json)，SHA-256 `a50421617b0cf5d7b7297744c595f63eb9050ec0bdb1473886fc5c6bf58ad40b`）：全包共 `81` 条定理、`114` 条声明、`279` 个环境常量（`3` 个子模块 + 纯导入根模块），仅标准公理（`['Classical.choice', 'Quot.sound', 'propext']`），`0` 警告，`--with-tampers`（`3` 项篡改测试）全部通过。*

- [`ContinuousLyapunovLaSalle.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/ContinuousLyapunovLaSalle.lean)（`6` 条定理、`12` 条声明、`48` 个环境常量）：
  - `lasalle_omega_limit_invariant_const_level`：对满足 `T2Space E` 的连续半流 `S : lasalle_Semiflow E`，若前向轨道闭包紧致且连续函数 `V` 沿轨非增，则 `lasalle_omegaLimit S x` 满足 `lasalle_InvarianceConclusion`：非空、紧致、前向不变，且 `V` 在其上取常数。
  - `converseLyap_exponential_stability`：在指数衰减 `‖S.flow t x‖ ≤ C * exp(-α * t) * ‖x‖` 下，Yoshizawa 构造 `converseLyap_yoshizawa S β x := ⨆ t : Set.Ici (0 : ℝ), Real.exp (β * t) * ‖S.flow t x‖`（`0 < β < α`）满足范数等价夹逼 `‖x‖ ≤ V x ≤ C * ‖x‖` 与严格指数下降 `V (S.flow s x) ≤ exp(-β * s) * V x`。
  - *反例壁垒：* `lasalle_noncompact_escape_wall` 以 `Φ t x = x + t`、严格递减 `V x = exp(-x)` 证明丧失紧致性时 `ω`-极限集为空。

---

## 四、双重不可推边界（`验 ⊭`、`独 ⊭`）与规则 2

1. **模世之界（`验 ⊭`）：** 有限通过前缀、有限样本或有限轨迹观测永不认证渐近或永恒成立的全局性质（`agree_refutes_closed_cert`）；每条正面定理均以类型中的结构前提为严格边界。
2. **律义之界（`独 ⊭`）：** 经 `Becoming.Kernel.Modal.ParamIndep`，任何热力学、学习理论、信道、因果、谱、博弈或动力系统定理均不推出规范取向、风险准则或行动目标。
3. **经验开放性（规则 2）：** 现实神经网络、热浴、因果网或社会系统是否满足形式前提，仍在形式证明之外保持开放，须经 [`TESTS.md`](../../../TESTS.md) 预注册实验检验。

---

## 五、可复现核验与全仓门禁状态

- **单包核验（`check_*.py --with-tampers`，Lean `v4.30.0-rc2`，`0` 警告，`0` 自定义公理）：**
  - `metamathematical-minimal-basis`（纯 `Init` 零公理 `[]`）：`631` 条定理 / `1,632` 条声明（`2,558` 环境常量），SHA-256 `3777509f80018f860dfd8b9ed6a51d2fd19b7ddb1797821d9f273df638f59543`。
  - `infinite-dim-operational`（`14` 项篡改测试）：`159` 条定理 / `223` 条声明（`563` 环境常量），SHA-256 `05fc196d6aeec35540adfa01e554460f72c57929cfac78c2822b4b9dce285312`。
  - `statistical-learning-bounds`（`24` 项篡改测试）：`215` 条定理 / `336` 条声明（`767` 环境常量），SHA-256 `f8ab3673b8f51138460f28dcf8871ddad221278c933906a71646130994be89d3`。
  - `observational-channels`（`3` 项篡改测试）：`85` 条定理 / `149` 条声明（`321` 环境常量），SHA-256 `dc7670c3cfc0b0ab789533e40317eb3e980c6ce4f2ddb12b12282f75d9812b`。
  - `probability-closure`（`9` 项篡改测试）：`144` 条定理（`15` L1 零公理 + `129` L2 标准公理）/ `158` 定义（`302` 声明，`581` 环境常量），SHA-256 `1d5b6e7629573e1fb7f63c2bb193e014c3da0e4023b0f7829ae318f212974bf2`。
  - `representation`（`10` 项篡改测试）：`217` 条定理 / `243` 条声明（`437` 环境常量），SHA-256 `adc29bfc78ec372dcacb59b92faa9469fe5e3f1a05c5198dbe26ac032ed69896`。
  - `constructive-synthesis`（`17` 项篡改测试）：`469` 条定理 / `709` 条声明（`1,624` 环境常量），SHA-256 `e04ecc6523c3c1c7385d9dd3bf27bae82f40bd0d56f807477dfc8bc50b74bf05`。
  - `real-dynamics`（`3` 项篡改测试）：`81` 条定理 / `114` 条声明（`279` 环境常量），SHA-256 `a50421617b0cf5d7b7297744c595f63eb9050ec0bdb1473886fc5c6bf58ad40b`。
- **分支 `antigravity/dfc1-wave2-20261208` 全仓门禁：**
  - `check_periphery.py --check-stale`：通过（`total: 139`、`stale_count: 0`、`tampers_owed: []`）。
  - `unittest`（`test_lean_manifest_sync`、`test_anti_drift_gates`、`test_duplicate_theorems`）：通过（`27/27`、`ratchet_violations: []`）。
  - `board.py check`：通过（`errors: []`、`rows: 15`、`clauses: 1`、`flagged: 0`）。
  - `research.py links`：通过（`files_checked: 5,871`、`links_checked: 227,617`、`broken: 0`）。
  - 说明：`theories/becoming/results/data/living-lenses.json`（仅 `file_count` 刷新）按 `HC1` 合入规范在分支上保持原状未动。
