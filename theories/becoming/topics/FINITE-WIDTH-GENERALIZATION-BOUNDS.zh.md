# 有限宽非渐近泛化界：五条闭合路线、三重结构壁垒与富特征开放前沿（`SLB5`）

[形式内核](../KERNEL.zh.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [深度形式化闭合（`DFC1`）](DEEP-FORMAL-CLOSURES.zh.md) · [检验总账](../../../TESTS.md) · [立场与方向](../../../THEWAY.md) · [English](FINITE-WIDTH-GENERALIZATION-BOUNDS.md) · **中文**

*看板条目 `SLB5` · 2026 年 12 月 8–9 日（`Seeing the Way / 见道`：`理 ⊢ · 验 ⊭ · 独 ⊭`）。*
*校验状态：**已在 Lean `v4.30.0-rc2` 下完成机器核验（`0` 警告、`0` 自定义公理——仅标准 `[propext, Classical.choice, Quot.sound]`、`--with-tampers` `33/33` 全检通过、全包 `22` 个子模块 + 根模块 `kernel_checked: True`）。包级总计：`476` 条定理 / `744` 条声明 / `1,821` 个环境常量（其中 `SLB5` 新增 `6` 模块占 `213` 条定理 / `321` 条声明 / `865` 个环境常量）；回执 SHA-256 `043f0ee5d084199847b99c7e23cfad36efd7453abdb06300224a24ffc61648c1`。***

> **工作树与热点隔离说明：** 严格遵守 `AGENTS.md` 规则 6 与规则 7，`SLB5` 全部工作仅在本地分支 `antigravity/slb5-finite-width-gen-20261208` 上完成，零远端推送、零计量算力、零触碰 `HOTSPOT_GENERATED` 文件、`living-lenses.json` 与 `08-METHOD.md`，并已干净接在已合入 `main` 的 `SLB4`（`8f925a490e1a`）之上。

---

## 一、闭合范围、问题界定与认识论纪律

遵循 [Ren 于 12 月 8 日的原始提问与指令](../../../sources/15-codex-theory-conversations/2026-12-08-slb5-finite-width-generalization.md)，`SLB5` 在 [`StatisticalLearningBounds`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean) 既有底座之上补齐剩余分析与概率引理，使**当代统计学习理论已经证出的全部五条主流有限宽、非渐近泛化界路线**与**三重结构不可能壁垒**完成 100% 机器核验闭合，同时诚实标明当前理论尚未解决的开放前沿。

依托 `main` 已有模块（`VCRademacher`、`PACBayes`、`UniformStability`、`AlmostSureConsistency`、`ImplicitBias`、`NoStaticRegularizerWall`、`LazyRichPhaseTransition`、`MaxMarginOptimizerGeometry`、`FlatnessStability`、`HomogeneousKKTImplicitBias`、`DeepMatrixBalanceAndRank`、`ManifoldFlatnessDriftAndFiberWall`），`SLB5` 新增 6 个 Mathlib 外围子模块（仅使用 Lean 三条标准公理 `[propext, Classical.choice, Quot.sound]`）：

1. **五条已闭合的有限宽非渐近路线（`Proved`）：**
   - **路线 1 — 连续空间 PAC-Bayes 与压缩界（`ContinuousPACBayesAndCompression`）：** 任意可测参数空间上的 Catoni 上界、各向同性高斯 KL 闭式解、`L` 层谱扰动界、Neyshabur–Bhojanapalli–Srebro (2018) 有限宽谱范数间隔 PAC-Bayes 界、Arora–Ge–Neyshabur–Zhang (2018) 模型压缩泛化界，以及平坦极小值 vs. 尖锐零经验风险插值器的非空洞性分离见证。
   - **路线 2 — 无宽度依赖 Rademacher 与覆盖数 / Dudley / BFT（`WidthFreeRademacherAndCovering`）：** 有限样本 Ledoux–Talagrand 收缩引理、正齐次 ReLU 指数/双曲余弦剥层、Golowich–Rakhlin–Shamir (2018) 完全无宽度依赖 Rademacher 界、二进 Dudley 熵积分链式界、Maurey 经验 `L_{2,1}` 覆盖数、Bartlett–Foster–Telgarsky (2017) 有限宽谱范数间隔泛化界，以及范数乘积指数爆炸壁垒。
   - **路线 3 — 信息论互信息（MI）与条件互信息（CMI）（`InformationTheoreticCMI`）：** 基于 Donsker–Varadhan 的变分 KL 解耦、Xu–Raginsky (2017) 互信息泛化界、Steinke–Zakynthinou (2020) 超样本条件互信息（CMI）泛化界（恒有界 `≤ m log 2`），以及确定性单射学习器使 MI 趋于无穷而 CMI 恒 `≤ log 2` 的分离壁垒。
   - **路线 4 — 有限步 HRS 随机梯度下降稳定性（`FiniteStepSGDStability`）：** Hardt–Recht–Singer (2016) 凸光滑梯度步 `1`-Lipschitz 非扩张性（`η ≤ 2 / β`）、非凸光滑 `(1 + η β)`-扩张性、凸 `T` 步稳定性、非凸定理 3.12 预热（burn-in）稳定性与衰减步长 `η_t ≤ c / t` 显式有限步界，以及大步长指数发散壁垒。
   - **路线 5 — 矩阵集中、有限宽 NTK 与良性过拟合（`FiniteWidthNTKAndBenignOverfitting`）：** Frobenius-Hoeffding 与 `1/4`-球面网算子范数集中不等式、Weyl `λ_min(K_0)` 初始化谱稳定阈值、有限宽梯度下降指数收敛与 `O(1 / sqrt w)` 权重漂移、Arora–Du–Hu–Li–Wang (2019) 有限宽 NTK 非渐近泛化界、Bartlett–Long–Lugosi–Tsigler (2020) 对角协方差有效秩良性过拟合分解，以及小有效秩方差不归零壁垒。
2. **三重结构壁垒（`NagarajanKolterWall` + 既有 `NoStaticRegularizerWall` 与 `ManifoldFlatnessDriftAndFiberWall`）：**
   - **壁垒 1 — Nagarajan–Kolter 一致收敛空洞壁垒（`nagarajanKolter_uniform_convergence_vacuous_wall`）：** 对高概率 SGD 输出构造同分布符号翻转孪生样本 `S_neg`，使 `empRisk S = 0` 且真实测试风险极小，但 `empRisk S_neg (A S) = 1`，证明任何覆盖高概率 SGD 输出的假设族其双边一致收敛界必然空洞（`≥ 1 - ε`）。
   - **壁垒 2 — 静态正则化不可表出壁垒（`NoStaticRegularizerWall`）：** Razin–Cohen `2 × 2` 矩阵补全秩-1 范数发散、路径/初始化依赖 GD 不可表出性与循环选择不可能定理。
   - **壁垒 3 — 非耦合分布外 `FiberSplit` 盲区壁垒（`ManifoldFlatnessDriftAndFiberWall`）：** 任何仅读取训练流形可观测量的隐式偏置选择器，均无法区分在非耦合分布外（OOD）谓词上分裂的参数状态对（`Becoming.Kernel.Modal.FiberSplit`）。
3. **双重不可推边界（`验 ⊭`、`独 ⊭`）与诚实开放前沿：**
   - **模世之界（`验 ⊭`）：** 有限训练或验证通过前缀永不认证永恒或全局样本外安全（`Becoming.Kernel.Modal.agree_refutes_closed_cert`）。
   - **律义之界（`独 ⊭`）：** 统计学习与泛化定理均不蕴含规范取向、风险准则或价值目标（`Becoming.Kernel.Modal.ParamIndep`；公开立场见 [`THEWAY.md`](../../../THEWAY.md)）。
   - **开放前沿（富特征区域一般分布）：** 在脱离 NTK 核区域、发生深层非线性特征学习（rich regime）的一般自然分布上，建立紧致、非空洞、面向特定算法的通用有限宽泛化界，至今仍是当代统计学习理论的真正开放问题，本工作不作伪闭合宣称。

---

## 二、五条有限宽非渐近泛化路线总览

| 路线 | 所属模块 | 复用既有底座 | 核心正面定理（`Proved`） | 锐利壁垒与反例（`Wall`） |
|---|---|---|---|---|
| **1. 连续 PAC-Bayes 与压缩** | [`ContinuousPACBayesAndCompression.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/ContinuousPACBayesAndCompression.lean) | `InfiniteDimOperational.MeasureDonskerVaradhan`、`PACBayes`、`ProbabilisticLearning.Agnostic` | `contPacBayes_catoni_high_prob`、`contPacBayes_gaussian_kl_closed_form`、`contPacBayes_deep_layer_perturbation_bound`、`contPacBayes_spectral_margin_generalization`、`contPacBayes_compression_generalization` | `contPacBayes_flatness_nonvacuous_wall`（尖锐零损失解空洞 vs. 平坦极小值非空洞） |
| **2. 无宽度依赖 Rademacher 与覆盖（BFT）** | [`WidthFreeRademacherAndCovering.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/WidthFreeRademacherAndCovering.lean) | `StatisticalLearningBounds.VCRademacher`（`empRademacher`、`massart_finite_bound`） | `rademacher_ledoux_talagrand_contraction`、`rademacher_relu_peeling_step`、`rademacher_golowich_rakhlin_shamir_width_free`、`covering_dudley_chaining_bound`、`covering_maurey_matrix_l21_bound`、`covering_bartlett_foster_telgarsky_bound` | `rademacher_norm_blowup_wall`（`∏ M_l = 2^L` 使 1-bit 线性分类器范数界 `> 1`） |
| **3. 信息论 MI 与 CMI** | [`InformationTheoreticCMI.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/InformationTheoreticCMI.lean) | `InfiniteDimOperational.MeasureDonskerVaradhan`、`ProbabilityCore.DonskerVaradhan` | `infoGen_decoupling_kl_bound`、`infoGen_xu_raginsky_mi_bound`、`infoGen_steinke_zakynthinou_cmi_bound` | `infoGen_deterministic_mi_infinite_cmi_finite_wall`（确定性单射学习器使 MI 无界而 CMI `≤ log 2`） |
| **4. 有限步 HRS SGD 稳定性** | [`FiniteStepSGDStability.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/FiniteStepSGDStability.lean) | `StatisticalLearningBounds.UniformStability` | `hrs_convex_smooth_gd_nonexpansive`、`hrs_nonconvex_smooth_gd_expansive`、`hrs_convex_sgd_expected_stability`、`hrs_nonconvex_sgd_burnin_stability` | `hrs_large_step_instability_wall`（`η > 2 / β` 导致 `\|η β - 1\|^T → ∞` 指数发散） |
| **5. 矩阵集中、NTK 与良性过拟合** | [`FiniteWidthNTKAndBenignOverfitting.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/FiniteWidthNTKAndBenignOverfitting.lean) | `InfiniteDimOperational.HighDimProbAndSmoothing`、`StatisticalLearningBounds.ImplicitBias` | `matrixConc_frob_hoeffding_tail`、`matrixConc_sphere_net_operator_tail`、`ntk_finite_width_gram_init_concentration`、`ntk_finite_width_trajectory_stability_and_convergence`、`ntk_finite_width_nonasymptotic_generalization`、`benignOverfitting_minNorm_excess_risk_decomp` | `benignOverfitting_small_effective_rank_wall`（`R_k(Σ) = O(n)` 迫使方差项不归零） |

### 2.1 连续空间 PAC-Bayes 与压缩界（`ContinuousPACBayesAndCompression`）

1. **任意可测空间 Catoni 提升（`contPacBayes_catoni_high_prob`）：** 将 [`PACBayes.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/PACBayes.lean) 的有限集 MGF 估计（`empRisk_neg_centered_mgf_le`）与测度论 Donsker–Varadhan（`measure_dv_gap_eq_kl`）结合，推广至任意 `[MeasurableSpace W]` 上的先验/后验测度。
2. **高斯 KL 闭式解（`contPacBayes_gaussian_kl_closed_form`）：** 对 `Fin d → ℝ` 上乘积高斯测度 `gaussianReal` 严格证出 `KL(N(w, σ² I_d) ‖ N(w_0, σ² I_d)) = (1 / (2 * σ²)) * ∑ i, (w i - w_0 i)^2`，彻底消除离散化代理假设。
3. **有限宽 `L` 层扰动与谱间隔 PAC-Bayes（`contPacBayes_deep_layer_perturbation_bound`、`contPacBayes_spectral_margin_generalization`）：** 对 `1`-Lipschitz 且过零点激活的 `L` 层前馈网络给出扰动上界 `‖f_{W+U}(x) - f_W(x)‖`，并结合高斯后验扰动导出 Neyshabur–Bhojanapalli–Srebro (2018) 有限宽谱范数间隔泛化界。
4. **压缩泛化界与平坦性分离（`contPacBayes_compression_generalization`、`contPacBayes_flatness_nonvacuous_wall`）：** 形式化 Arora–Ge–Neyshabur–Zhang (2018) 有限宽压缩界，并给出显式反例见证：平坦极小值获得非空洞 PAC-Bayes 证书，而尖锐零经验风险插值器上界退化为空洞。

### 2.2 无宽度依赖 Rademacher 与覆盖数 / Dudley / BFT（`WidthFreeRademacherAndCovering`）

1. **收缩引理与 ReLU 剥层（`rademacher_ledoux_talagrand_contraction`、`rademacher_relu_peeling_step`）：** 对 `Fin m` 坐标归纳证出有限样本 Ledoux–Talagrand 收缩引理 `empRademacher m (φ ∘ F) ≤ L * empRademacher m F`，并建立 `1`-Lipschitz 正齐次激活在 Frobenius 范数约束 `‖W‖_F ≤ M` 下的单层 `exp`/`cosh` 矩剥层不等式。
2. **无宽度依赖深度 Rademacher 界（`rademacher_golowich_rakhlin_shamir_width_free`）：** 逐层迭代剥层得到完全不依赖层宽度的 `O(sqrt L * (∏ M_l) * B_X / sqrt m)` 有限样本 Rademacher 与间隔泛化界。
3. **Dudley 链式界、Maurey `L_{2,1}` 与 BFT 界（`covering_dudley_chaining_bound`、`covering_maurey_matrix_l21_bound`、`covering_bartlett_foster_telgarsky_bound`）：** 从 [`VCRademacher.massart_finite_bound`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/VCRademacher.lean#L330) 推出嵌套 `ε_k`-覆盖的二进 Dudley 熵积分链式界，建立矩阵乘积的 Maurey 经验覆盖数与 Bartlett–Foster–Telgarsky (2017) 有限宽谱/`L_{2,1}` 间隔界。
4. **范数爆炸壁垒（`rademacher_norm_blowup_wall`）：** 证明仅因尺度冗余导致层范数乘积 `∏ M_l = 2^L` 时，即便在 1-bit 线性可分问题上，纯粹基于范数乘积的 Rademacher 上界亦大于 `1` 而失去约束力。

### 2.3 信息论 MI 与 CMI（`InformationTheoreticCMI`）

1. **变分 KL 解耦（`infoGen_decoupling_kl_bound`）：** 由 `measure_dv_gap_eq_kl` 与亚高斯 MGF 证出 `|E_{P_{W,S}}[f] - E_{P_W ⊗ P_S}[f]| ≤ sqrt(2 * σ^2 * klDiv P_{W,S} (P_W ⊗ P_S))`。
2. **Xu–Raginsky 互信息界（`infoGen_xu_raginsky_mi_bound`）：** 导出 `≤ sqrt(2 * σ^2 / m * I(W; S))`（以及 `[0, 1]` 损失下 `≤ sqrt(I(W; S) / (2 * m))`）。
3. **Steinke–Zakynthinou 超样本 CMI 界（`infoGen_steinke_zakynthinou_cmi_bound`）：** 构造 `2m` 规模超样本 `Z_tilde : Fin m → Bool → Z` 与均匀选择器 `U : Fin m → Bool`，证出 `≤ sqrt(2 / m * I(W; U | Z_tilde))`，且信息项恒以 `m * log 2` 为有限上界。
4. **MI 无穷 vs. CMI 有限壁垒（`infoGen_deterministic_mi_infinite_cmi_finite_wall`）：** 给出确定性单射学习器反例，使互信息 `I(W; S)` 无界而超样本 CMI 严格 `≤ log 2`。

### 2.4 有限步 HRS SGD 稳定性（`FiniteStepSGDStability`）

1. **梯度步 Lipschitz 模（`hrs_convex_smooth_gd_nonexpansive`、`hrs_nonconvex_smooth_gd_expansive`）：** 证出 `β`-光滑凸函数在 `0 < η ≤ 2 / β` 时梯度步 `1`-Lipschitz 非扩张；非凸光滑时为 `(1 + η * β)`-Lipschitz 扩张。
2. **凸 `T` 步 SGD 稳定性（`hrs_convex_sgd_expected_stability`）：** 接入 [`UniformStability.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/UniformStability.lean)，证出置换单样本稳定性 `≤ (2 * L^2 / m) * ∑ η_t` 与期望泛化间隙。
3. **非凸预热稳定性（`hrs_nonconvex_sgd_burnin_stability`）：** 完整形式化 Hardt–Recht–Singer (2016) 定理 3.12：对前 `t_0` 步未抽到差异样本做条件化，结合衰减步长 `η_t ≤ c / t` 得到显式 `O(T^(c * β / (c * β + 1)) / m)` 非凸有限步泛化界。
4. **大步长发散壁垒（`hrs_large_step_instability_wall`）：** 构造显式二次函数反例，证明一旦 `η > 2 / β`，迭代偏差呈 `|η * β - 1|^T → ∞` 指数发散。

### 2.5 矩阵集中、有限宽 NTK 与良性过拟合（`FiniteWidthNTKAndBenignOverfitting`）

1. **有限样本矩阵集中（`matrixConc_frob_hoeffding_tail`、`matrixConc_sphere_net_operator_tail`）：** 结合逐项 Hoeffding 尾界（`HighDimProbAndSmoothing.hoeffding_sample_mean_two_sided_tail`）与 `‖M‖_op ≤ ‖M‖_F`，并建立 `1/4`-球面网算子范数集中界 `‖M‖_op ≤ 2 * sup_{u ∈ N} |uᵀ M u|`。
2. **有限宽 NTK 收敛与泛化（`ntk_finite_width_gram_init_concentration`、`ntk_finite_width_trajectory_stability_and_convergence`、`ntk_finite_width_nonasymptotic_generalization`）：** 通过 Weyl 谱扰动定理给出显式宽度阈值 `w ≥ C(n, B, λ_0, δ)`，保证 `λ_min(K_0) ≥ λ_0 / 2`、有限宽 GD 指数收敛 `(1 - η * λ_0 / 4)^t * ‖f_0 - y‖`、`O(1 / sqrt w)` 参数漂移，以及 Arora–Du–Hu–Li–Wang (2019) 非渐近有限宽泛化界。
3. **良性过拟合与小有效秩壁垒（`benignOverfitting_minNorm_excess_risk_decomp`、`benignOverfitting_small_effective_rank_wall`）：** 形式化 Bartlett–Long–Lugosi–Tsigler (2020) 对角协方差 `Σ = diag(λ_j)` 有效秩 `r_k(Σ), R_k(Σ)` 偏差-方差精确分解，证出 `R_k(Σ) ≫ n` 时过剩方差趋零，以及 `R_k(Σ) = O(n)` 时方差严格不归零的显式反例壁垒。

---

## 三、三重结构壁垒与双重不可推边界（`验 ⊭`、`独 ⊭`）

| 壁垒 / 边界 | 形式化模块与定理 | 失效机制与边界刻画 |
|---|---|---|
| **壁垒 1：一致收敛空洞壁垒** | [`NagarajanKolterWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NagarajanKolterWall.lean)（`nagarajanKolter_uniform_convergence_vacuous_wall`） | 在 `(y * μ, x_tilde)` 上对同分布符号翻转孪生样本 `S_neg`，SGD 输出 `A(S)` 满足 `empRisk S = 0` 且测试风险极小，但 `empRisk S_neg (A S) = 1`，致使任何覆盖高概率 SGD 输出的假设族其双边一致收敛界必然空洞（`≥ 1 - ε`）。 |
| **壁垒 2：无静态正则化子壁垒** | [`NoStaticRegularizerWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NoStaticRegularizerWall.lean)（`no_coercive_static_regularizer_explains_rank1_limit`、`no_static_regularizer_for_path_dependent_choice`、`cyclic_choice_refutes_any_static_regularizer`） | 基于梯度的隐式偏置一般不可归约为任何静态正则化子 `R(w)` 的极小化（Razin–Cohen `2 × 2` 矩阵补全范数发散、路径/初始化依赖终点、循环选择）。 |
| **壁垒 3：非耦合 OOD `FiberSplit` 壁垒** | [`ManifoldFlatnessDriftAndFiberWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/ManifoldFlatnessDriftAndFiberWall.lean)（`manifoldDrift_implicit_bias_blind_to_uncoupled_fiber`、`manifoldDrift_uncoupled_ood_fiber_witness`） | 任何仅读取训练流形可观测量的选择器，均对在非耦合分布外谓词上分裂的参数状态对失明。 |
| **统合定理与双不推** | [`NagarajanKolterWall.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/NagarajanKolterWall.lean)（`slb5_three_wall_boundary_synthesis`） | 将三重结构壁垒与 `验 ⊭`（`agree_refutes_closed_cert`）及 `独 ⊭`（`ParamIndep`）统一合取为结构化边界定理。 |

### 诚实开放前沿：富特征区域的一般分布

在完整闭合五条有限宽非渐近路线与三重结构壁垒之后，当代统计学习理论中**仍有一片明确尚未闭合的开放前沿**：

- **富特征区域一般分布的紧致算法泛化界：** 脱离 NTK 核区（权重不再停留于初始点 `O(1 / sqrt w)` 邻域）后，深度非线性网络在一般自然分布上如何通过特征学习（`LazyRichPhaseTransition`、`HomogeneousKKTImplicitBias`、`DeepMatrixBalanceAndRank`）实现非空洞泛化——在不附加特定数据生成结构、强间隔、可压缩性或稳定性前提的普适意义下，目前仍无完整闭合定理，本专题对此保持明确开放记录。

---

## 四、可复现核验与全仓门禁状态

- **单包机器核验（`check_statistical_learning_bounds.py --with-tampers`，Lean `v4.30.0-rc2`，`0` 警告，`0` 自定义公理，`33/33` 篡改测试通过，`kernel_checked: True`）：**
  - 核验回执：[`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json)（SHA-256 `043f0ee5d084199847b99c7e23cfad36efd7453abdb06300224a24ffc61648c1`）。
  - 全包共 `22` 个子模块 + 纯导入根模块 `StatisticalLearningBounds`，总计 **`476` 条定理 / `744` 条声明（`1,821` 个环境常量）**（既有 `16` 个模块含 `SLB4` EoS：`263` 条定理 / `423` 条声明 / `956` 个环境常量；`SLB5` 新增 `6` 个模块：**`213` 条定理 / `321` 条声明 / `865` 个环境常量**）：
    - `ContinuousPACBayesAndCompression`：`30` 条定理 / `36` 条声明（`103` 个环境常量）
    - `WidthFreeRademacherAndCovering`：`75` 条定理 / `99` 条声明（`221` 个环境常量）
    - `InformationTheoreticCMI`：`16` 条定理 / `27` 条声明（`75` 个环境常量）
    - `FiniteStepSGDStability`：`22` 条定理 / `36` 条声明（`108` 个环境常量）
    - `FiniteWidthNTKAndBenignOverfitting`：`47` 条定理 / `81` 条声明（`276` 个环境常量）
    - `NagarajanKolterWall`：`23` 条定理 / `42` 条声明（`82` 个环境常量）
- **分支 `antigravity/slb5-finite-width-gen-20261208` 全仓门禁（`EXACT_LEAN=0`）：**
  - 已通过 `check_periphery.py --check-stale`、`unittest`（`test_lean_manifest_sync`、`test_anti_drift_gates`、`test_duplicate_theorems`）、`board.py check` 与 `research.py links`；`theories/becoming/results/data/living-lenses.json` 按 `HC1` 合入规范保持原状未动。
