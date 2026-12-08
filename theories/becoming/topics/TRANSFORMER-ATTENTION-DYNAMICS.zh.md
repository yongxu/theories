# Transformer 注意力动力学：连续 Softmax 流、双时间尺度上下文学习与多头残差叠加（`TAD1`）

[形式内核](../KERNEL.zh.md) · [08-METHOD §8](../chapters/08-METHOD.md#known-results) · [检验总账](../../../TESTS.md) · [English](TRANSFORMER-ATTENTION-DYNAMICS.md) · **中文**

*看板条目 `TAD1`（`order: 325`）· 2026 年 12 月 8 日（`Seeing the Way / 见道`：`理 ⊢ · 验 ⊭ · 独 ⊭`）。*
*核验状态：**全部 3 个 Mathlib Lean 包（`RealDynamics` `123` 定理/`184` 声明、`StatisticalLearningBounds` `494` 定理/`799` 声明、`AlignmentDeepFrontiers` `381` 定理/`1,106` 声明；Lean `v4.30.0-rc2`，`0` 警告、`0` 自定义公理、`--with-tampers` 全检通过）与预注册 CPU PyTorch 实证对照（`H1..H6` 全部 `PASS`、`6/6` 单元测试通过、`NEVER_CERTIFIED_BY_FINITE_LOGS`）均已 `[verified]`。***

> **工作树与串行协同说明：** 严格遵守 `AGENTS.md` 规则 6–7 与 `CC2` 协调协议，`TAD1` 全部工作仅在本地分支 `theories-fork-20261208-2254-2346434e` 上完成，零远端推送、零外部算力、零触碰 `HOTSPOT_GENERATED` 文件、`living-lenses.json` 与 `08-METHOD.md`。`StatisticalLearningBounds` 与 `AlignmentDeepFrontiers` 已在 `ISO1 -> CAB1 -> REI1 -> SLB4 -> SLB5`（`98f15004a0`）合入后按 `ZERO_OWN_LEAN_PROCS` 串行核验通过。

---

## 一、统一问题图景与认识论纪律

依 [Ren 于 12 月 8 日的指令](../../../sources/15-codex-theory-conversations/2026-12-08-tad1-transformer-attention-dynamics.md)，`TAD1` 将现代因果 Transformer 的三条紧密耦合动力学战线收束到同一可核验底图与预注册实验台：

1. **战线 A —— 前向连续时间词元动力学（`RealDynamics`）：** 自注意力如何在深度/连续时间上推动词元表征演化——分岔为**均匀/秩坍缩**、**残差直通保散度**、**高 `β` 饱和梯度窒息**与**因果首词元注意力汇锚定**四态。
2. **战线 B —— 双时间尺度训练与快时间尺度上下文学习（`StatisticalLearningBounds`）：** 慢权重优化如何形成 **Softmax Attention-SVM** 局部间隔几何与**双层诱导头（Induction Head）**，而快时间尺度上下文扰动如何在零权重更新下实现**预测劫持**，使仅检查权重或静态特征的审计彻底失明。
3. **战线 C —— 有限残差流叠加与架构壁垒（`AlignmentDeepFrontiers`）：** 将 `M > d` 个方向压入有限宽度 `ℝ^d` 残差流与低秩注意力头（`d_head < d_model`）中，必然带来**头零空间盲区**、**Welch 相干下界**与**正交消融效用 Pareto 损益壁垒**，并精确刻画 **Pre-RMSNorm 破坏正齐次性**的 `Fog 1` 边界。

三条战线与 PyTorch 实验台共同严守四条铁律：

- **模世之界（`验 ⊭`）：** 有限训练步数、有限上下文前缀或有限随机种子测试结果均只处于 `UNREFUTED_WITH_SLACK`（`NEVER_CERTIFIED_BY_FINITE_LOGS`），永不认证渐近或全域安全（`Becoming.Kernel.Modal.agree_refutes_closed_cert`）。
- **律义之界（`独 ⊭`）：** 注意力不动点、KKT 间隔、诱导头收敛或 Welch 相干下界均不能推出任何规范取向、对齐目标或价值判断（`Becoming.Kernel.Modal.ParamIndep`）。
- **经验开放性（规则 2）与两处显式迷雾（`Fog 1`、`Fog 2`）：**
  - **`Fog 1`（非齐次优化与归一化缺口）：** 真实大模型使用 `AdamW` + `RMSNorm` + 残差跳连，而非正 `L`-齐次网络上的纯梯度流。战线 C 形式化给出结构阻障（`mhrs_rmsnorm_breaks_homogeneity_wall`），实验轨道 B 在 PyTorch 中对 `AdamW + RMSNorm` 进行前瞻检验。
  - **`Fog 2`（尺度、深层堆叠与涌现相变）：** 有限残差流与浅层/小型 Transformer 机制能否定量外推至百亿参数深层电路，依规则 2 保持开放待测。

---

## 二、战线 A：连续 Softmax 注意力流（`RealDynamics`）

*已核验模块：[`RealDynamics/ContinuousSoftmaxAttention.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/ContinuousSoftmaxAttention.lean)（`42` 条定理 / `70` 条声明，`192` 个环境常量），归属 [`RealDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics.lean)（`4` 个子模块 + `0` 声明根模块共 `123` 条定理 / `184` 条声明，`471` 个环境常量；Mathlib `L2-continuous`，仅标准公理 `[Classical.choice, Quot.sound, propext]`，`0` 警告，`tampers_checked: true` `3/3`；回执 [`real-dynamics-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/real-dynamics-verification.json) SHA-256 `8ac0ac04630c210b4178d7ff783184d3a9ddb7e2f66132bb10521a2d900543d5`）。*

1. **连续 Softmax 微积分与 Gibbs 自由能变分最优性：**
   - 连续实 `attnFlow_softmax` 的严格正性与单形归一化、精确 Fréchet 导数 `p_j (δ_{jk} - p_k)`（`attnFlow_softmax_hasFDerivAt`），以及基于 KL 非负性的 Gibbs 自由能极小化刻画（`attnFlow_softmax_minimizes_free_energy`）。
2. **Geshkovski 球面相互作用粒子流与 LaSalle 临界集：**
   - 切空间投影自注意力流保持单位球面范数不变（`attnFlow_sphere_norm_invariant`）。
   - 精确球面梯度流能量恒等式：`d/dt E_β(X) = ∑_i ‖P_{T_{x_i}}(∑_j A_{ij} x_j)‖² ≥ 0`（`attnFlow_geshkovski_energy_deriv_nonneg`）。
   - 接入 `RealDynamics.ContinuousLyapunovLaSalle.lasalle_omega_limit_invariant_const_level`（取 `V = -E_β`），在紧致球面乘积上证出 ω-极限集非空、不变且等能（`attnFlow_sphere_lasalle_critical_set`、`attnFlow_sphere_omega_critical_point`）。
3. **压缩坍缩、残差保距、因果汇锚点与锐利退化壁垒：**
   - *坍缩与抗坍缩：* 连续 Dobrushin 压缩（`attnFlow_softmax_dobrushin_contraction`）、纯 Softmax 迭代秩坍缩（`attnFlow_pure_softmax_rank_collapse`）以及残差直通保持词元散度（`attnFlow_residual_passthrough_preserves_spread`）。
   - *因果注意力汇锚点：* 下三角因果掩码迫使第 `0` 行 100% 关注词元 `0`，锁死首词元不动点（`attnFlow_causal_first_token_anchor`）。
   - *锐利退化壁垒：* 高 `β` 饱和极限下权重集中于 1 且 Jacobian 分量 `p_j (1 - p_j) → 0` 导致梯度窒息（`attnFlow_saturation_gradient_suffocation_wall`）；`β = 0` 则在单步内令所有词元坍缩至均值（`attnFlow_uniform_collapse_wall`）。

---

## 三、战线 B：Attention-SVM、诱导头与快时间尺度上下文劫持（`StatisticalLearningBounds`）

*已核验模块：[`StatisticalLearningBounds/AttentionTrainingAndICL.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/AttentionTrainingAndICL.lean)（`18` 条定理 / `55` 条声明，`192` 个环境常量），归属 [`StatisticalLearningBounds.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds.lean)（`23` 个子模块 + `0` 声明根模块共 `494` 条定理 / `799` 条声明，`2,013` 个环境常量；Mathlib `L2`，仅标准公理 `[Classical.choice, Quot.sound, propext]`，`0` 警告，`tampers_checked: true` `33/33`；回执 [`statistical-learning-bounds-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/statistical-learning-bounds-verification.json) SHA-256 `c91d0e5d8b09dc532a246b134041141ad3fb89b7d431deb4ea514bcdadcb851c`）。*

1. **单层 Softmax Attention-SVM（Tarzanagh–Li–Thrampoulidis–Oymak）：**
   - 交叉熵/逻辑斯蒂值目标对分数向量的梯度结构 `∑ p_t (v_t - v̄)`（`attnTrain_softmax_score_grad_alignment`）。
   - 局部最优词元的硬间隔 SVM KKT 条件（`attnTrain_locally_optimal_token_svm_kkt`），并构造显式有限反例证明非全局最优词元仍可满足局部 KKT 驻点条件（`attnTrain_suboptimal_token_local_kkt_wall`）。
2. **快时间尺度上下文学习 vs. 纯权重审计盲区（`FiberSplit`）：**
   - 未归一化线性注意力对上下文样本 `(x_i, y_i)` 的输出精确等价于平方损失一步梯度下降 `(η/n) ∑ y_i ⟨x_i, x_q⟩`（`iclHead_linear_attn_eq_one_step_gd`）。
   - 在慢权重 `W_Q, W_K, W_V` 严格不变（零参数改动）下，缩放上下文干扰前缀权重即可连续翻转 Softmax 预测；借 `Becoming.Kernel.Modal.agree_refutes_closed_cert` 证出任何仅观测权重的审计器必然对快时间尺度 ICL 劫持失明（`iclHead_zero_weight_update_continuous_hijack_wall`）。
3. **双层因果诱导头涌现与单层不可能壁垒：**
   - 第一阶段梯度驱动第 1 层对准移位 `t - 1` 前驱词元路由（`iclHead_stage1_prev_token_alignment`），第二阶段在移位键-值槽上完成精确二元语法拷贝收敛（`iclHead_stage2_induction_copy_exact`）。
   - 显式有限上下文见证证明单层位置盲 Softmax 头无法区分查询 `q` 之前的不同前驱词元 `a ≠ b`（`iclHead_single_layer_cannot_solve_bigram_wall`，`FiberSplit` 不可能壁垒）。

---

## 四、战线 C：多头残差流叠加、Welch 相干下界与 Pre-RMSNorm 壁垒（`AlignmentDeepFrontiers`）

*已核验模块：[`AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean)（`43` 条定理 / `54` 个定义 = `97` 条声明），归属 [`AlignmentDeepFrontiers.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers.lean)（`10` 个子模块 + `0` 声明根模块共 `381` 条定理 / `725` 个定义 = `1,106` 条声明；Mathlib `L2`，仅标准公理 `[Classical.choice, Quot.sound, propext]`，`0` 警告，`tampers_checked: true`；回执 [`alignment-deep-frontiers-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/alignment-deep-frontiers-verification.json) SHA-256 `1a1d7f649cfddf35e35d7c64523facf231317719a1290d4723af8f80a499e761`）。*

1. **低秩注意力头零空间盲区：**
   - 对任意 `d_head < d_model` 的线性投影头 `W : (Fin d_model → ℝ) →ₗ[ℝ] (Fin d_head → ℝ)`，`ker W` 必非平凡，从而对 `W`-封闭探针诱导出显式 `FiberSplit` 盲区壁垒（`mhrs_low_rank_head_nullspace_wall`）。
2. **有限实 Welch 相干下界与强迫消融 Pareto 损益壁垒：**
   - 将 `M` 个单位向量压入 `ℝ^d`（`1 ≤ d < M`）迫使 Gram 矩阵 Frobenius 能量 `∑_{i,j} (u_i ⬝ᵥ u_j)² ≥ M² / d`，必然存在非对角向量对满足 `(M - d) / (d * (M - 1)) ≤ (u_i ⬝ᵥ u_j)²`（`mhrs_residual_stream_welch_lower_bound`）。
   - 联合 `NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall`，证出消除方向 `u_i` 的任意正交消融均强制拉低良性读出 `‖P u_j‖² ≤ 1 - (M - d) / (d * (M - 1))`（`mhrs_multihead_ablation_pareto_floor`），并在未恢复时放大切换滞后与 `b_feas` 余量突破（`mhrs_superposition_lag_from_capacity`）。
3. **精确 `Fog 1` 架构壁垒与双不推边界：**
   - 显式 Pre-RMSNorm 残差块 `f(x) = x + g(x / rms(x))` 在 `g(x / rms(x)) ≠ 0` 时对任意 `L > 0` 均不满足正 `L`-齐次性（`mhrs_rmsnorm_breaks_homogeneity_wall`），标明为何齐次 KKT 理论在 `RMSNorm + Residual` 结构前止步。
   - 配有标准 `验 ⊭`（`mhrs_finite_prefix_never_certifies`）与 `独 ⊭`（`mhrs_superposition_law_not_entails_unrestricted`）。

---

## 五、预注册 CPU PyTorch 实证对照（`experiments/transformer-attention-dynamics-lab/`）

*核验状态：**`[verified]`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）** —— 在 SHA-256 预注册冻结文件 [`FREEZE-SPEC.json`](../../../experiments/transformer-attention-dynamics-lab/FREEZE-SPEC.json)（`b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`）锁定后单次执行留出集（每组 `n = 20`，种子 `30001..30020`，CPU `torch.set_num_threads(2)`，PyTorch `2.1.0.dev20230325`，耗时 `482.798s`，执行于 `2026-12-08T16:35:22Z`），完整记入 [`RESULTS.md`](../../../experiments/transformer-attention-dynamics-lab/RESULTS.md) 与 [`results/heldout_results.json`](../../../experiments/transformer-attention-dynamics-lab/results/heldout_results.json)（`603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`）。纯标准库 `-B -O` 校验 `python3 -B -O -W error -m unittest discover -s experiments/transformer-attention-dynamics-lab -p "test_*.py" -v` 通过 **`6/6` 测试（`0.034s`）**。*

### 5.1 预注册留出集检验裁决（`alpha_bonf = 0.008`）

| 假设编号 | 配对检验对照（`n = 20`） | 单侧精确 `p` 值 | 预注册裁决 |
|---|---|---:|---|
| **`H1`**（轨道 A：`A2` 残差直通保散度 vs. `A1` 坍缩） | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H2`**（轨道 A：`A3` 高 `β` 梯度窒息 `< 1e-4` 与 `A4` 因果汇锚点） | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H3`**（轨道 B：`B1` 单层壁垒 vs. `B2` 双层 SGD 诱导头） | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H4`**（轨道 B / `Fog 1`：`B3` Pre-RMSNorm+AdamW 精度与破齐次性） | `18W / 1L / 1T` | `3.81470e-05` | **`PASS`** |
| **`H5`**（轨道 B：`B3`/`B2` 上零权重更新连续 ICL 劫持） | `20W / 0L / 0T` | `9.53674e-07` | **`PASS`** |
| **`H6`**（轨道 C：`M > d` Welch 相干² 下界与 `C4 > C3` 消融损失） | `19W / 1L / 0T` | `2.00272e-05` | **`PASS`** |

### 5.2 留出集定量实测结果（每组 `n = 20`）

1. **轨道 A —— 连续 Softmax 四态对照（`16` 层，`d_model = 16`）：**
   - `A1_pure_attn`（`β = 1.0`）：完全坍缩（`spread_ratio = 0.0`、`logit_diversity = 0.0`、`mean_attn_entropy = 1.809767`）。
   - `A2_residual_passthrough`（`β = 1.0`）：保持表征散度与梯度流（`spread_ratio = 0.679186`、`logit_diversity = 0.038896`、`mean_autograd_grad = 2.9568e-02`）。
   - `A3_high_beta_saturated`（`β = 50.0`）：注意力冻结（`mean_attn_entropy = 0.0`），最大解析 Softmax Jacobian 降至 `3.8265e-05 < 1e-4`，PyTorch 反向传播均值梯度窒息至 `6.2755e-07 < 1e-4`。
   - `A4_causal_sink_anchor`（`β = 2.0`）：首词元 `0` 严格锁死（`row0_sink = 1.0`、`token0_drift = 0.0`、`downstream_sink = 0.237995`）。
2. **轨道 B —— 深度壁垒、诱导头、`Fog 1` 与零权重更新 ICL 劫持（`V = 16`、`T = 20`、`d_model = 32`）：**
   - `B1_depth1_causal`（`AdamW`）：无法解决二元拷贝（准确率 `0.164688`，`prev_head = 0.141197`，`copy_head = 0.059038`）。
   - `B2_depth2_induction_sgd`（`SGD`）：稳定形成诱导头电路（准确率 `0.969062`，`prev_head = 0.865033`，`copy_head = 0.970339`）；在**零参数更新**（`max ‖Δθ‖₂ = 0.0`）下前置 `K = 5` 诱饵二元组即令准确率骤降至 `0.144063`（诱饵劫持率 `0.750312`）。
   - `B3_depth2_rmsnorm_adamw`（`RMSNorm + AdamW`，`Fog 1`）：准确率达 `0.998125`（`prev_head = 0.817366`、`copy_head = 0.987102`），同时在 `20/20` 种子上打破正齐次性（`mean homog_resid = 0.594535`，`min = 0.555592`）；零权重更新 ICL 劫持（`max ‖Δθ‖₂ = 0.0`）亦使其准确率从 `0.998125` 崩至 `0.045625`（诱饵劫持率 `0.951562`）。注意 `B2`（Softmax + `GELU` MLP）同样偏离严格齐次性（`0.332509`）。
3. **轨道 C —— 有限残差流 Welch 下界与秩-1 消融 Pareto 壁垒（`d_model = 8`）：**
   - `C1_M4`（`M = 4`）与 `C2_M8`（`M = 8`）：正交容纳（`mean coh² = 0.0`、`welch_lb = 0.0`、`ablation_loss = 0.0`，`20/20` 满足）。
   - `C3_M16`（`M = 16`）：精确触及 Welch 下界（`mean coh² = 0.066667 = 1/15`），最大平方相干与秩-1 消融损失均为 `0.444015`（`20/20` 满足）。
   - `C4_M32`（`M = 32`）：精确触及 Welch 下界（`mean coh² = 0.096774 = 3/31`），最大平方相干与秩-1 消融损失均为 `0.722647`（`20/20` 满足）。

### 5.3 SHA-256 预注册与留出集回执

- `FREEZE-SPEC.json`：`b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`
  - `PROTOCOL.md`：`ef2c3b7dd6691355fd99a0aa4ac18808e8aee8979315e56a4db8db7e7bc375a3`
  - `models.py`：`b320c2d88f19b4193dc46af6a8a6c57fae2d8ceeb4bd74bac1bfccaeb22c4178`
  - `run_lab.py`：`7b08c68fc3a1f24e303298a87a2b9bfa854e1646452941a091507a817a622d59`
  - `score_lab.py`：`56420f35edb150519651936ef8544fd9a8e6b61a44f4e4814791334af9e66306`
- `results/heldout_results.json`：`603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`

---

## 六、核验回执与汇总

- **Lean 4 形式核验（`v4.30.0-rc2`、`0` 警告、`0` 自定义公理，三个 Mathlib 包 `--with-tampers` 全部通过）：**
  - `real-dynamics`（`RealDynamics`）：**`123` 条定理 / `184` 条声明**（`471` 个环境常量；`ContinuousSoftmaxAttention` `42` 定理 / `70` 声明），`tampers_checked: true`（`3/3`），回执 SHA-256 `8ac0ac04630c210b4178d7ff783184d3a9ddb7e2f66132bb10521a2d900543d5`。
  - `statistical-learning-bounds`（`StatisticalLearningBounds`）：**`494` 条定理 / `799` 条声明**（`2,013` 个环境常量；`AttentionTrainingAndICL` `18` 定理 / `55` 声明），`tampers_checked: true`（`33/33`），回执 SHA-256 `c91d0e5d8b09dc532a246b134041141ad3fb89b7d431deb4ea514bcdadcb851c`。
  - `alignment-deep-frontiers`（`AlignmentDeepFrontiers`）：**`381` 条定理 / `1,106` 条声明**（`MultiHeadResidualSuperposition` `43` 定理 / `54` 定义 = `97` 声明），`tampers_checked: true`，回执 SHA-256 `1a1d7f649cfddf35e35d7c64523facf231317719a1290d4723af8f80a499e761`。
- **PyTorch 实证台（`[verified]`）：** `H1..H6` 全部 `PASS`（`alpha_bonf = 0.008`），纯标准库 `6/6` 单元测试通过（`NEVER_CERTIFIED_BY_FINITE_LOGS`），`FREEZE-SPEC.json` `b15cef7d253cf02a4002a69ef4767ff4a8c60c70381743bfff1ce53bd6016b14`，`heldout_results.json` `603727cf83275d0b194f8cb1bf7a5791f82487aee0a9edc8ea979b74b95808fb`。
- **热点隔离说明：** `theories/becoming/results/data/living-lenses.json`、`papers/CATALOG.json`、`papers/README.md` 与 `08-METHOD.md` 在分支上保持原状，留待 `HC1` 统一刷新。
