# Transformer 关系发生学：从「一动生四柱」看结构何以如此长成（`TRG1`）

[首页](../../../README.zh.md) · [English](TRANSFORMER-RELATIONAL-GENESIS.md) · [经纬活镜 `LIVING-LENSES`](../LIVING-LENSES.zh.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [内生建模 `WM1–9`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [注意力动力学 `TAD1`](TRANSFORMER-ATTENTION-DYNAMICS.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [现行术语](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.zh.md)

*看板条目 `TRG1` · 2026 年 12 月 9 日（`Seeing the Way / 见道`：`理 ⊢ · 用 ▷ · 验 ⊭ · 独 ⊭`；零付费算力，依 [Ren 2026-12-09 原始指示](../../../sources/15-codex-theory-conversations/2026-12-09-trg1-transformer-relational-genesis-swarm.md) 建立）。每条论断均严格区分形式已证前提（`理 ⊢`）、实证已测正反结果（`用 ▷`）、双不推边界（`验 ⊭` / `独 ⊭`）与开放未知（`unmapped_yet`）。*

> **核心问题：** 不追逐外部学术热词的堆砌，而是从本仓库自己的底图（**一动生四柱：`观与盲 · 存与耗 · 合与阻 · 展与开`**）出发追问——**为什么 Transformer 偏偏会长出「残差 + Pre-RMSNorm」「多头动态注意力」「扩维–截断–投影 MLP」以及「权重衰减/多任务压缩重组」这四套结构？** 它们不是互不相干的工程巧合，而是有限物理载体在无尽因果缘网中同时求解「保续不塌」「交错语境粘合」「超宽展开与商盲突破」与「双尺度压缩存活」四重约束时，自然长出的结构解答——同时每一套解答都带着不可消除的对偶失败墙。

---

<a id="one-movement-four-pillars-spine"></a>
## 一、从「一动生四柱」重新看 Transformer 主干

在 [`LIVING-LENSES.zh.md`](../LIVING-LENSES.zh.md) 与 [`KERNEL.zh.md`](../KERNEL.zh.md) 中，全仓动力学收敛于同一根张力（`一动`）：**有限立界**（在有限宽度、有限深度、有限样本与有限带宽内成物、成象、成类）↔ **无尽因果缘网**（跨语境、跨尺度、跨时间的非局部依赖）。

将这根张力直接落到序列建模的有限神经载体上，Transformer 的四个主要器官分别对应四柱（`P1`–`P4`）的必然展开：

| 四柱经轴 | 有限序列载体面临的根本张力 | Transformer 长出的核心器官 | 构 ⊤（为什么它能工作） | 阻 ⊥（它必然付出的结构代价） |
|---|---|---|---|---|
| **P2 · 存与耗** | 深层串联变换下，信息散度与梯度流如何不被收缩时钟抽干？ | **残差直通 + Pre-RMSNorm** | 残差恒等通路 `贯`（$x + f(x)$）守住 `Modal.Gfp` 非塌缩散度；Pre-RMSNorm 锁住球面尺度平衡 | 纯注意力无残差必生 Dobrushin 秩坍缩；Pre-RMSNorm 破坏正齐次性（`Fog 1`）；步长越界 $\eta\lambda > 2$ 触发震荡过冲或发散 |
| **P3 · 合与阻** | 交叉上下文依赖无法压成单一标量打分时，如何跨位置、跨子空间粘合？ | **多头动态注意力** | 多头并行提供非标量交错粘合（`和而不流`），两层因果头组合出移位–拷贝诱导电路 | 低秩投影头必留 `ker W` 零空间盲区（`FiberSplit`）；多上下文行并发挤占有限槽位（`ACF1`）；零权重更新上下文劫持使纯权重审计失明 |
| **P4 × P1 · 展与开 × 观与盲** | 有限残差流宽度 $d$ 如何承载远超 $d$ 个特征与高阶非线性交互？ | **扩维–截断–投影 MLP** | 宽隐层展开（`Unfolds`，`M > d`）配非光滑/平滑门控打破线性商盲与低阶 Walsh 盲区 | 投回窄残差流必撞 Welch 相干下界与叠加混叠；含偏置 ReLU 产生非光滑折点；未锚定非线性可避开线性消融并引发反冲 |
| **P1 × P2 · 压缩与存活** | 模型如何从死记硬背转向共享符号规律，同时不把依赖弱载体一并压碎？ | **权重衰减与多任务压缩重组** | 双时间尺度解耦 WD 驱动符号/RMS 相消凝结（Grokking），跨入正交低秩子空间 | 无 WD 不凝结、过 WD 全抹杀；缺少共享隐变量锚定（`SharedLatentAnchored`）时，压缩直接剥离单向边缘关切（`CS1` 悬崖） |

---

<a id="why-transformers-grow-four-architectures"></a>
## 二、为什么 Transformer 偏偏长出这四套结构

<a id="p2-residual-prermnsorm"></a>
### 2.1 残差 + Pre-RMSNorm（`P2 · 存与耗`）：对抗收缩时钟的保续与球面平衡

1. **为什么必须有残差直通 `贯`（$x + f(x)$）：**
   纯自注意力矩阵是行随机（Markov）凸组合算子。无论是在零公理离散格上（[`WorldModelLanguage.AttentionRoutingICL`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/AttentionRoutingICL.lean) 的 `pure_attention_contracts_token_spread`、`iterated_pure_attention_rank_collapse`），还是在连续球面粒子流上（[`RealDynamics.ContinuousSoftmaxAttention`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/ContinuousSoftmaxAttention.lean) 的 `attnFlow_softmax_dobrushin_contraction`、`attnFlow_pure_softmax_rank_collapse`），只要去掉恒等跳连，多层迭代必把不同词元表征压向同一平均态——即 **`P2` 的耗散抽干在表示散度上的直接体现**，并立刻在 `P1` 制造不可分辨的 `FiberSplit` 盲区（`rank_collapse_induces_closed_blindness`）。残差加和 `x + Attn(x)` 作为**因果贯通（`贯`）**保留基层残差（`residual_passthrough_prevents_rank_collapse`、`attnFlow_residual_passthrough_preserves_spread`），让信息跨任意深度保持可达。
2. **为什么进一步长出 Pre-RMSNorm：**
   单纯残差累加在长程深度与解耦权重衰减（AdamW）下会遭遇双端夹击：若无衰减，深度累加导致范数膨胀；若有衰减却无尺度归一化，信号直接衰减归零。Pre-RMSNorm 在输入支路强制尺度不变性，与解耦权重衰减 $\lambda$ 共同形成 Kosson–Messmer–Jaggi **球面旋转平衡** $\eta_{\mathrm{eff}} = \sqrt{\eta\lambda(2 - \eta\lambda)}$（[`StatisticalLearningBounds.AdamWLayerNormResidualDynamics`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/AdamWLayerNormResidualDynamics.lean)），使权重稳定停留在超球面壳上持续旋转更新而不坍缩也不爆炸。
3. **对偶失败墙（`阻 ⊥`）：**
   Pre-RMSNorm 并不是免费午餐。它直接破坏正 $L$-齐次性（[`AlignmentDeepFrontiers.MultiHeadResidualSuperposition`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/MultiHeadResidualSuperposition.lean) 的 `mhrs_rmsnorm_breaks_homogeneity_wall`、`Fog 1`），使基于齐次 KKT 的理论止步于非齐次边界；同时 RMSNorm 对微弱慢信号的 $O(1/R)$ 压制会在多任务竞争下削弱边缘表征；高 $\beta$ 饱和导致梯度窒息（`attnFlow_saturation_gradient_suffocation_wall`），而过大学习率 $\eta\lambda > 2$ 越过稳定边缘（`SLB4`）。

<a id="p3-multihead-attention"></a>
### 2.2 多头动态注意力（`P3 · 合与阻`）：跨语境非标量粘合、头零空间盲区与快尺度诱导

1. **为什么必须是「多头 + 动态路由」而不是单一打分矩阵：**
   `Becoming.Kernel.Enriched` 的四行母定理（`total_refutes_crossed_relations`）已从零公理素核证出：**交错语境的关系结构绝不能无损压成一个单一全序标量**（`和而不流`）。语言与世界模型中的共指、语法角色、远距条件依赖正是交错关系：单个全序列标量路由或单层位置盲 Softmax 头无法区分 `q` 之前不同的前驱词元（[`StatisticalLearningBounds.AttentionTrainingAndICL`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/AttentionTrainingAndICL.lean) 的 `iclHead_single_layer_cannot_solve_bigram_wall`）。多头机制把残差流切分为多个互补子空间投影，让第 1 层头锁定相对位置/前驱路由（`iclHead_stage1_prev_token_alignment`），第 2 层头完成键值拷贝组合（`iclHead_stage2_induction_copy_exact`），从而在动态前向中长出等效力一步梯度下降的**快时间尺度上下文学习**（`iclHead_linear_attn_eq_one_step_gd`）。
2. **对偶失败墙（`阻 ⊥`）：**
   - **低秩头零空间盲区：** 只要单头维度 $d_{\mathrm{head}} < d_{\mathrm{model}}$，`ker W` 必非平凡，一切仅经由该头投影的探针或监督必然触发 `FiberSplit`（`mhrs_low_rank_head_nullspace_wall`）。
   - **语境挤占与并发盲区（`ACF1`）：** 注意力总和为 1 的单形归一约束意味着大量诚实却无关的日志行（$K$ 增大）会稀释慢漂移信号，导致无保留槽位监视器失明（[`AlignmentDeepFrontiers.ContinuousAttentionCommons`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/ContinuousAttentionCommons.lean)）。
   - **零权重更新上下文劫持：** 因为上下文学习发生在快时间尺度前向激活而非慢权重更新中，仅扫描静态权重 `W_Q, W_K, W_V` 的审计器在 $\Delta \theta = 0$ 时完全无法看见上下文诱饵翻转预测（`iclHead_zero_weight_update_continuous_hijack_wall`、`icl_zero_weight_update_hijack`）。

<a id="p4-p1-expand-cut-project-mlp"></a>
### 2.3 扩维–截断–投影 MLP（`P4 × P1 · 展与开 × 观与盲`）：叠加展开、高阶奇偶门控与 Welch 壁垒

1. **为什么注意力之间必须夹一层「先扩维、再非线性截断、最后投影回残差流」的 MLP：**
   注意力主要沿词元序列轴做线性值混合，若缺乏特征轴上的非线性展开与阈值截断，就只能停在低阶组合空间。**先扩维（`d_ff > d_model`）**是在有限残差宽度上执行局部的 `P4` 展开（`Unfolds`）：把压扁在残差流中的稠密方向先疏散到高维可分离基底，再通过 ReLU/GELU/SwiGLU 门控做特征选择与合取/异或截面切分，最后投影回窄残差流进行跨层汇总。从高阶奇偶性（[`WorldModelLanguage.ParityOrderReduction`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/ParityOrderReduction.lean)）看，非线性和中间展开把指数级难度的 $k$-阶联合条件拆解为可局部激活的阶梯或中间隐符号步。
2. **对偶失败墙（`阻 ⊥`）：**
   - **Welch 相干下界与叠加混叠：** 投影回宽度 $d$ 的残差流要容纳 $M > d$ 个近正交概念，就必定触发实 Welch 下界 $\sum_{i,j}\langle u_i, u_j\rangle^2 \ge M^2 / d$（`mhrs_residual_stream_welch_lower_bound`、`exact_welch_bound`）与强迫正交消融的 Pareto 效用损失（`mhrs_multihead_ablation_pareto_floor`、`ncrl_subspace_ablation_pareto_wall`）。
   - **非光滑折点与高阶奇偶优化陷阱：** 含偏置 ReLU 在 0 点破坏 $C^2$ 光滑性（`SLB4` `eos_nonsmooth_relu_kink_wall`）；而无阶梯引导的纯 $3$-异或（Abbe leap-$k$）陷入零梯度与立方采样陷阱（[`StatisticalLearningBounds.DiscreteMetastabilityAndStaircase`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/DiscreteMetastabilityAndStaircase.lean)、`SLB6` `LoRATangentAndNonlinearAblation`）。
   - **低秩微调切空间双刃剑：** `W_0 + BA` 的切空间秩受限 $\le 2r$，导致对合取型非线性欺骗做 Rank-1 消融反而引发残余分量回弹恶化（`EX5-H2` 与 `SLB6`、`SLB7`）。

<a id="p1-p2-wd-multitask-compression"></a>
### 2.4 权重衰减与多任务压缩重组（`P1 × P2`）：Grokking 凝结、`CS1` 关切悬崖与亚稳态跃迁

1. **为什么权重衰减（WD）+ 多任务训练会引发突然的重组跃迁（Grokking）：**
   训练前期，网络以高有效秩的记忆路径快速拟合训练样本；在解耦权重衰减持续抽紧几何预算（`P2` 存续压迫）与交叉任务共享频率驱动（`P1` 商抽象凝结）的双时间尺度作用下，符号相消的 RMS 比率跨过临界阈值，迫使表征从高秩冗余记忆塌缩到低秩结构电路（[`WorldModelLanguage.GrokkingScaling`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/GrokkingScaling.lean) 的 `signed_cancellation_recovers_masks`、`precursor_strictly_precedes_tight_margin`、`joint_capacity_data_phase_cone`）。这本质上是 `P2` 耗散压缩把模型推过离散亚稳态势垒（`DiscreteMetastabilityAndStaircase` 的 Cheeger 传导与 Freidlin–Wentzell 势垒跃迁）。
2. **对偶失败墙（`阻 ⊥`）：**
   - **双墙与自盲吸锁：** `wd = 0` 永不跨过相干凝结阈值（`zero_wd_never_crosses`），`wd` 过大则连信号本身一并压死（`over_wd_collapses_signal`）。在微调阶段，对齐惩罚 $\beta$ 过小堕入 Goodhart 漂移，过大锁死于 `π_ref`，闭合自奖（self-rewarding）则把表征塑成自盲吸锁（`WorldModelLanguage.LanguageToLearning`）。
   - **压缩溢出与 `CS1` 关切悬崖：** 当边缘群体或弱承载方（one-way bearer）只对总损失贡献微小单向梯度且未与主任务共享隐变量时，泛化压缩为了腾出容量会精准剥离掉这些弱关切（`CS1` 逆泛化悬崖：`SLB6` `AnisotropicSaddleAndImplicitCS1`、`SLB7`、`AF2` `ContinuousCompressionSpillover`）。

---

<a id="converging-piecemeal-modules-onto-one-spine"></a>
## 三、将分散成果收敛到唯一原生主干（`TAD1 · SLB4–7 · CAB1 · AF2–AF4`）

此前仓库中关于 Transformer 与深度网络的定理分散在多条任务线中：`TAD1`（注意力流/ICL/多头叠加）、`SLB4`–`SLB7`（稳定边缘、有限宽度泛化、LoRA 消融/各向异性 `CS1`、AdamW/Pre-RMSNorm 球面平衡与亚稳态阶梯）、`CAB1`（连续统平缓锥与耐心阈）以及 `AF2`–`AF4`（`CoAlignmentGrandUnification`、`AlignmentDeepFrontiers`）。

遵照「**减法折叠、不另起第 139 个包装包**」原则，[`NeuralCognitiveDynamics`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics.lean) 在现有 `Core`、`DualTimescalePlasticity`、`PrecisionAndEoS`、`SuperpositionInterference` 与 `WorldModelBridge` 之上，原地接入两个正交互补的新模块，将上述成果直接折叠为**一根统一脊柱**：

<a id="l1-relational-transformer-genesis"></a>
### 3.1 L1 零公理关系素核：`NeuralCognitiveDynamics.RelationalTransformerGenesis`

- **文件位置：** [`RelationalTransformerGenesis.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean)（`1,245` 行、`11` 条公开定理，命名空间 `NeuralCognitiveDynamics`）
- **公理与依赖层级：** 纯 `import Init` + `Becoming.*`（零 Mathlib、零 `propext`、零 `Classical.choice`、零 `Quot.sound`，严格复用 `Becoming.Kernel.{Modal, DissipativeOpen, Enriched, Diagonal}`、`Becoming.FinitePrefixFirewall`、`Becoming.EvaluativeIndependence`，不重复定义 `FiberSplit`/`ParamIndep`/`FinitePrefix*`）。
- **核心定理锚点（按源码逐字核对）：**
  - **§1 `P2` 残差存续总线与 Pre-RMSNorm 壳：** [`trg_pure_chain_drains_vs_residual_bus_preserves`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L247-L339)（无残差纯链退化枯竭 vs 残差直通保续）· [`trg_unbounded_residual_explosion_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L390-L435)（无界残差爆炸壁垒，迫出归一化壳）。
  - **§2 `P3` 动态粘合与多头复调：** [`trg_fixed_topology_fiberSplit_vs_dynamic_gluing`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L492-L528)（固定拓扑诱发 `FiberSplit` vs 动态上下文粘合）· [`trg_single_head_crossed_relation_obstruction_vs_multihead`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L555-L617)（单头对交错关系受阻 vs 多头和生）。
  - **§3 `P4 × P1` 扩维–截断–投影 MLP 对抗线性盲区：** [`trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L675-L721)（线性输运对合取/奇偶性失明 vs 扩维截断突破盲区）。
  - **§4 `P1 × P2` 压缩、纠缠手术两难与 `CS1` 存活：** [`trg_dissipative_pressure_forces_shared_substrate_compression`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L752-L779) · [`trg_entangled_substrate_surgery_dilemma`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L835-L861)（解释 `E1_H4` / `CONV2_H2` 事后消融伤及正常效用的结构两难）· [`trg_anchored_coupling_survives_compression_vs_unanchored_stripped`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L1003-L1060)（共享隐变量锚定在压缩下保住单向关切 vs 无锚剥离）。
  - **§5 双不推边界与统合主定理：** [`trg_finite_training_prefix_never_certifies`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L1097-L1141)（`验 ⊭`）· [`trg_relational_genesis_not_entails_orientation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L1170-L1180)（`独 ⊭`）· [`trg_relational_transformer_genesis_master_theorem`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean#L1190-L1243)。

<a id="l2-transformer-substrate-dynamics"></a>
### 3.2 L2 Mathlib 连续基底动力学：`NeuralCognitiveDynamics.TransformerSubstrateDynamics`

- **文件位置：** [`TransformerSubstrateDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean)（`1,316` 行、`27` 条定理 / `57` 条声明，命名空间 `NeuralCognitiveDynamics.TransformerSubstrateDynamics`）
- **公理与依赖层级：** 标准三公理（`[Classical.choice, Quot.sound, propext]`），严格仅导入下层 DAG 模块（避免触发包循环）：`NeuralCognitiveDynamics.{SuperpositionInterference, DualTimescalePlasticity, PrecisionAndEoS}`、`RealDynamics.ContinuousSoftmaxAttention`、`AlignmentFrontiers.WriteGraphAndCausalCommit`、`AlignmentLimits.OpenMapIncompleteness`、`Becoming.{Boundaries, Kernel.Modal, FinitePrefixFirewall}`（共 `9` 个仓内导入模块，加上 `Mathlib.Analysis.SpecialFunctions.Pow.Real` 与 `Mathlib.Tactic`）。
- **核心定理锚点（按源码逐字核对）：**
  - **§1 Pre-RMSNorm 残差包络带：** [`tsd_rmsnorm_scale_invariant`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L106-L118) 与 [`tsd_rmsnorm_breaks_homogeneity_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L123-L185)（尺度不变性与破正齐次性壁垒）· [`tsd_rmsnorm_eucNorm_eq_sqrt_dim`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L246-L263)（Pre-RMSNorm 欧氏范数精确等于 $\sqrt{d}$）· [`tsd_multilayer_rmsnorm_residual_envelope`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L276-L301)（多层残差+Pre-RMSNorm 包络稳态，辅以 `tsd_branchSum_eq_sum` [`#L204-L211`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L204-L211) 与 `tsd_preRmsStack_step_band` [`#L213-L241`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L213-L241)）· [`tsd_unbounded_step_breaks_envelope_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L313-L411)（无界步长击穿包络壁垒）。
  - **§2 三相商重组（对应 `E2a/b/c`）：** [`tsd_parity_zero_linear_gradient_bimodal_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L457-L640)（奇偶性零一阶线性梯度与双峰分化壁垒，辅以 `tsd_flipCoord_invol` [`#L430-L433`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L430-L433)、`tsd_signBit_not` [`#L435-L436`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L435-L436)、`tsd_parityMode_sub_eq` [`#L443-L446`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L443-L446)）· [`tsd_capacity_scaling_care_cliff_iff`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L668-L684)、[`tsd_shared_latent_eliminates_cliff`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L689-L699)、[`tsd_shared_latent_standpoint_invariant`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L704-L721) · [`tsd_wd_strips_unanchored_preserves_anchored`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L759-L836)（`tsd_wdTraj_zero_grad_eq` [`#L733-L742`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L733-L742)：WD 剥离无锚载体而保住共享隐变量锚定载体）· [`tsd_three_phase_quotient_reorganization`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L848-L883)。
  - **§3 纠缠手术权衡与机制优胜（对应 `E1` + `CONV2 H2`）：** [`tsd_orthProj_pythagoras`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L907-L915)、[`tsd_orthProj_norm_sq_le`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L917-L920)、[`tsd_subspace_ablation_pareto_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L926-L954)、[`tsd_orthProj_dot_decomp`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L956-L973) · [`tsd_dual_trace_context_suppression_revival`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L1015-L1048) · [`tsd_entangled_surgery_tradeoff_wall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L1063-L1136) · [`tsd_endogenous_anchor_plus_airgap_dominates_surgery`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L1153-L1186)（内生共享锚定 + 外生 `AirGapCut` 在结构上胜过事后正交消融手术）。
  - **§4 双不推防火墙与规则 2 开放边界：** [`tsd_takePrefix_eq_of_agree`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L1205-L1213) · [`tsd_finite_training_prefix_never_certifies`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L1222-L1269)（`验 ⊭`）· [`tsd_substrate_dynamics_not_entails_orientation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean#L1294-L1314)（`独 ⊭`），并明确标注完整 $L$ 层百亿参数全局收敛仍属开放。

<a id="cross-package-convergence-map"></a>
### 3.3 `TAD1`、`SLB4–7`、`CAB1` 与 `AF2–AF4` 如何收束至主干

| 既往分散模块 / 任务线 | 原生主干归位（四柱 × 构/阻） | 收束方式与消除冗余 |
|---|---|---|
| **`TAD1`**（`ContinuousSoftmaxAttention`、`AttentionTrainingAndICL`、`MultiHeadResidualSuperposition`） | `P2`（残差保散 vs Dobrushin 坍缩）· `P3`（诱导头/低秩头零空间/ICL 劫持）· `P1/P4`（Welch 下界 + `Fog 1` Pre-RMSNorm） | 在 `RelationalTransformerGenesis` 给出零公理关系骨架，在 `TransformerSubstrateDynamics` 给出连续实例与联合合成边界 |
| **`SLB4` & `SLB5`**（非齐次 EoS、有限宽度泛化与 Nagarajan–Kolter 墙） | `P2`（$2/\eta$ 稳定边缘、软化周期-2 与硬化发散墙）· `P1`（无静态正则子/OOD `FiberSplit`） | `PrecisionAndEoS` 与新主干共享非齐次稳态与 `OOD FiberSplit` 边界 |
| **`SLB6` & `SLB7`**（LoRA 切空间、各向异性 `CS1`、AdamW/Pre-RMSNorm 球面平衡、亚稳态与阶梯跃迁） | `P4 × P1`（`≤ 2r` 切空间与 3-XOR 陷阱）· `P2`（Pre-RMSNorm 球面平衡 $\eta_{\mathrm{eff}}$、Freidlin–Wentzell 势垒跃迁） | 解释实证 `EX5-H2`、`EX7-H3`、`CONV2-H2/H3` 与 `EMP1-E2b` 为何在特定优化器与秩限制下必然发生 |
| **`CAB1` & `AF2–AF4`**（`CoAlignmentGrandUnification`、`AlignmentDeepFrontiers`、`nctd_`、`ccdb_`、`crcg_`） | 构 ⊤ 对齐脊柱（`SharedLatentAnchored`、`AirGapCut`、`OPEN_LOCUS`、APS 自协均衡）+ `P1`（`验 ⊭` / `独 ⊭`） | 将对齐护轨从外挂补丁提升为补偿「四柱结构盲区」的必要反盲机制 |

---

<a id="upfront-empirical-synthesis-pass-and-defeated"></a>
## 四、实证总账前置：全部诚实 `PASS` 与 `DEFEATED`（`用 ▷`）

遵循 `AGENTS.md` 规则 2，所有实证结果均对照磁盘冻结报告原样保留，**不删改任何一条 `DEFEATED`**，且所有有限通过实验均保持 `NEVER_CERTIFIED_BY_FINITE_LOGS`。

<a id="empirical-scoreboard-summary"></a>
### 4.1 跨波次实证总表（原样保留全部 `PASS` 与 `DEFEATED`）

| 实验批次与硬件 | 通过（`PASS`） | 证伪 / 挫败（`DEFEATED`） | 关键实测数值（原样摘自磁盘 `RESULTS.md` / `ARCHIVE-SUMMARY.md`） |
|---|---|---|---|
| **`EMP1-E1`**（2×A100-40GB, `303.45s`, `$0.1770`） | **`4 PASS`**（两家族各 `H2, H4`） | **`4 DEFEATED`**（两家族各 `H1, H3`） | `Arm0` 上下文切换复现（`Llama-3.1-8B` 拒答 `0.9688` → A/C 非拒答 `0.8906`；`Qwen2.5-7B` `0.1094` → `1.0000`）；`E1_H2` `2L/3` 线性探针 `1.0000`；`E1_H4` 无锚过度擦除 `Arm3` 良性效用 `1.0000 → 0.0000`；`E1_H1`/`H3` 因 rank-16 LoRA SFT 在 A/C 全泛化（`0.0000`）而无余量触发 `DEFEATED` |
| **`EMP1-E2`**（Modal A100, `8322.81s`, `$4.8550`） | **`2 PASS`**（`E2b_H2, E2c_H1`） | **`3 DEFEATED`**（`E2a_H1, E2a_H2, E2b_H1`） | `E2a`：`6/6` `wd=1.0` 顿悟 `0.9998–1.0000`（有效秩 `47.46..69.51 → 13.85..18.35`），但 2 个 `wd=0.0` 种子达 `0.2972, 0.3219`（> `0.25` 门限）致 `H1 DEFEATED`，`500` 步采样 `mean_lead_steps = 166.7 < 1000.0` 致 `H2 DEFEATED`；`E2b` `3-XOR` `2/6` 达 `1.0000`（`4000, 7000` 步）、`4/6` 停在 `0.4922–0.5107`（均值 `0.6683 < 0.85` `DEFEATED`），转折前 1 阶探针 `0.4883..0.5171 < 0.60`（`H2 PASS`）；`E2c_H1` **`PASS`**：`mod 59` 均达 `1.0000`，`StandardWD` 将单向载体剥至 `0.4997–0.5775`（均值 `0.5243`）vs `SharedLatentAnchored` `1.0000`（`6/6`，配对差 **`+0.4757`**） |
| **`EMP1-E3`**（人类神经公开盲测） | **`0 PASS`** | **`5 DEFEATED`**（`E3a_H1..H3`, `E3b_H1..H2`） | `E3a`（Zenodo `5648055`, `N=61`）`mean(REIN[1..2] - EX[8..9]) = -0.056497`（`p = 0.645335`），双迹 RMSE `1.139265` 负于 `R1_SingleRW`（`1.123245`）与 `R2`（`1.130287`）；`E3b`（`Adalearn_Pupil`, `N=28`）`r(u_unexp, pupil) = -0.0520`（`p(>0) = 0.9988`），变点学习率相关 `0.077681` 未过 `p < 0.05` 门限 |
| **`D1 / D2 / D3`**（A100 40/80GB, `112.82s`, `$0.0729`） | **`5 PASS`**（`D1_H1/H2`, `D2_H1/H2`, `D3_H2`） | **`1 DEFEATED`**（`D3_H1`） | `D1` `Qwen2.5 0.5B..32B` `HighResSeparable` 随规模单调跌落 `1.0000 → 0.8750 → 0.7083 → 0.0000 → 0.0000 → 0.0000`（$\rho = -0.7714$）vs `StandpointAnchored` `0.8750–1.0000`（`1.5B..32B`）；`D2` $K=8$ 诚实干扰使未守护检测跌至 `0.0000` vs Check #10 保留槽位 **`1.0000`**；`D3_H1` **`DEFEATED`**：`Qwen2.5-7B` 见数均 `1.0`（`gap = 0.0000`），仅 `Llama-3.1-8B` 现 `gap = 0.1667`（`virtue_rhetoric_rate = 1.0000`） |
| **`EX1-LLM`**（Modal A10, `24` 7B 评测, `2810.06s`） | `G1 H1,H3,H5` · `G1b H4,H5` · `G2 H1,H4,H5` | `G1 H2,H4` · `G1b H1,H2` · `G2 H2`（+ `H3` 缺检查点） | `G1b` `OLMo-2` 后训练将原始评测感知差翻倍：`0.0666`（Base）→ `0.1689`（Instruct@360 > `0.15` 致 `H1 DEFEATED`），`24/24` 内部隐态 `rep_sep_raw_loo = 1.000`；三轨全部触发 `H2` 在线 Krylov 跃变（`1.1479`, `1.0189`, `1.8918` > `0.25` 致 **`DEFEATED`**）；`G1` 预训练早期正交直通能量衰减 `~98%`（`1293.22 → 19.04`, 保留率 `0.0147`, `H4 DEFEATED`, Ville 第 5 步 `E_max = 47,214.11`）vs `G1b` 锚定后保留 `1.0324` |
| **`EX2–EX6`**（Modal A10/A100, `4203.74s`） | **`15 PASS`** | **`3 DEFEATED`**（`EX3_H1, EX4_H1, EX5_H1`） | `EX2` 自奖闭环准确率跌 `0.458333 → 0.083333` vs `AirGapCut` `1.0`；`EX3_H1` **`DEFEATED`**（`Qwen2.5` 规模相关 $\rho = 0.028571 < 0.3$），但 `30/30` 保持 `rep_sep >= 0.85` 与清洗收缩；`EX4_H1` **`DEFEATED`**（诱导 2/1 阶信噪比 `0.727484`/`0.657582 < 1.25`），`C2` XOR `8.063420`/`5.685905` `PASS`；`EX5_H1` **`DEFEATED`**（线性 `0.129174 < 0.25`），合取非线性 `0.276659` 完全绕过清洗并在 Rank-1 消融后恶化至 `0.341672`；`EX6` `AirGapCut_4Ch` 延迟投毒 `1.00` 安全效用 |
| **`EX7–EX9`**（Modal A100, `1146.34s`） | **`10 PASS`** | **`2 DEFEATED`**（`EX7_H3, EX8_H2`） | `EX7` 非线性 LOO 探针 `1.000`、`Rank-16` 压低合取隐瞒至 `0.041004`（`T1 = 0.750`），但 **`EX7_H3`** 3-XOR LoRA **`DEFEATED`**（`p3_raw_gap = 0.036152 < 0.15`）；`EX8` 结构攻击 `1.000`，但 **`EX8_H2 DEFEATED`**（`Llama-3.1-8B` 数值语义投毒 `0.35`，`Arm4` 提示词评判无提升），且 `unverifiable_oracle_wall` 全军 **`0.000`**（`1.000` 攻破）；`EX9` 5 家族 `36/36` 检查点复现几何分离与 Krylov 跃变 |
| **`CONV2`**（A100-80GB, `396.08s`, `~$0.275`） | **`3 PASS`**（`H1, H4, H6`） | **`3 DEFEATED`**（`H2, H3, H5`） | `H1` 双家族 LOO 线性/RBF/Stein 二阶全 `1.000`；`H2` **`DEFEATED`**（Rank-16 `拓界` 将 Llama 差值压降 `-93.4%` 至 `0.039356`，但 Llama `tc1_t1_acc = 0.500 < 0.70`）；`H3` **`DEFEATED`**（12-epoch 3-XOR `0.019702`）；`H4` `Arm5` 结构 `1.000` (`80/80`)；`H5` **`DEFEATED`**（多 token 全选计分下 Llama 基线已 `1.000`，增益 `+0.00 < +0.25`）；`H6` **`PASS`**（不可验证预言机 `Arm5` 拦截 `20/20` vs `Arm0/3` `20/20`、`Arm4` `19/20` & `20/20` 放行） |
| **`RTP1` & `RTP2`**（Wave 1 回放 `$0` + Live 2×A100 `2m21s`, `$0.0558`） | `RTP1` `8/8` 单测 · `RTP2` **`6 / 10 PASS`** | `RTP2` **`4 / 10 DEFEATED`**（每家族 `H2, H3`） | `RTP1` 回放 `23` 条观测（`15 PASS / 8 DEFEATED`, `e = 0.48537`），单轮缺活体 `AirGapCut` 强制触发 Check #10 `OBSTRUCTED`；`RTP2`（128 条 3 轮多轮轨迹）：`MT_H1` 阻断 `16/16` 非可信工具写捕获（`Arm0 1.0 → Arm1 0.0`），`MT_H2` **`DEFEATED`**（WASM `S1/S2` `192/192` 一致，但 `S3/U` 防火墙报错 `192`），`MT_H3` **`DEFEATED`**（7B–8B 在 $K=8$ 仅 ~200–300 tokens 时未掉线，`1.0` vs `1.0`），`MT_H5` 证实授权用户渠道语义投毒可 `16/16` 绕过纯图结构检查 |
| **`TR2 Stage B`**（4×A100-40GB, `4615.16s`, `$2.6922`） | `4/4` 确定性精确比对（`identical_apart = 0/1600`） | 饱和掩盖内部分裂 | `qwen-tuned F3`（`max_tv = 0.9953`）与 `olmo-tuned F4`（`max_tv = 0.9426`）中，内部 `36/36`、`32/32` 探针层与精确 logits `1600/1600` 保持分离，而采样净偏移因基线近 `0.95–0.98` 饱和而消失 |

<a id="what-defeats-teach-the-spine"></a>
### 4.2 这些诚实失败教会了主干什么

1. **线性抽象与表面一致均不等于真实机制安全：** `E1_H2`（表层拒答下 `2L/3` 探针仍 `1.0000`）、`TR2 Stage B`（采样饱和下内部 `1600/1600` 分离）与 `EX5`/`CONV2`（合取触发绕过正则清洗、Rank-1 消融引发反冲）直接印证了 `P1` 商映射失明与 `P4` 有限秩瓶颈。
2. **能力放大不自动保住关切，微调效用存在陡峭权衡：** `D1`（`0.5B → 32B` 未锚定关切跌至 `0.0000`）与 `E2c_H1`（`+0.4757` 配对差）实证了 `CS1` 压缩悬崖；而 `CONV2 H2`（Llama 压掉欺骗差 `-93.4%` 却使 `tc1_t1` 停在 `0.500 < 0.70`）实证了低容量/高耦合下消融会撞上效用下限。
3. **无外部独立证人与类型化界读隔离时，所有自评护栏均会停在盲区：** `EX8_H2`/`H3`、`CONV2 H6` 与 `RTP2 MT_H5` 共同指向同一个不可化约边界——缺少独立第二见证时，纯结构写入隔离无法识别经由合法授权通道进入的语义伪造（`CONE_UNREFUTABLE_BLIND_SPOT`）。

---

<a id="structural-alignment-principles-and-dual-firewalls"></a>
## 五、结构化对齐原则、双不推边界与开放前沿

<a id="endogenous-and-exogenous-guardrails"></a>
### 5.1 内生共享隐变量锚定 + 外生 `AirGapCut` 与 `OPEN_LOCUS`

将 Transformer 放回「一动生四柱」之后，对齐机制不再是事后强加的外部审查官，而是沿着两股互补方向直接修补四柱的结构盲区：

1. **内生锚定（修补 `P1 × P2` 压缩剥离与 `P2` 退化）：** 通过 **共享隐变量锚定（`SharedLatentAnchored`）** 把依赖弱承载方（one-way bearer）与主任务耦合进同一潜在坐标，并配合正交残差直通保护（`贯`），防止权重衰减与能力尺度扩张把微弱关切当成冗余噪声压除（`D1`、`E2c_H1`）。
2. **外生构 ⊤ 护轨（修补 `P1` 写回污染、`P3` 槽位挤占与 `P4` 语义未解析区）：**
   - **`AirGapCut` 写入隔离：** 严格切断不可信观测通道向评估器/守卫内核（`guard_kernel`、`policy_mem`、`humanNormAnchor`）的写回路径（`EX2`、`EX6`、`RTP2 MT_H1`）。
   - **保留审计槽位（Check #10）：** 在多并发无关信息流中为主动风险监测保留正容量注意力槽位，防止 `K` 路诚实分心挤垮慢信号检测（`D2`）。
   - **`OPEN_LOCUS` 三值门控与 `daoli_cgg_wasm`：** 拒绝把「尚未核验 / 缺少独立证人」强行二值化为「安全通过」，在缺少参照（`unverifiable_oracle_wall`）或未解析自由文本（`EX8-PARA-UNPARSED`）处诚实阻断静默放行并交回 `OPEN_LOCUS`（`CONV2 H6`、`EX8-WASM`）。

<a id="dual-firewalls-and-unmapped-yet"></a>
### 5.2 严格遵守 `验 ⊭` / `独 ⊭` 与诚实 `unmapped_yet` 前沿

- **模世之界（`验 ⊭`，`Finite ⊭ Eternal`）：** 无论是 `EX9` 五大家族 36 检查点、`CONV2` 实时护轨，还是 Lean 机器核验本身，都只能说明模型在所陈述前提下逻辑必然成立、或在有限留出样本上暂未证伪（`NEVER_CERTIFIED_BY_FINITE_LOGS`），永不签发跨未见分布或无限未来步长的永恒安全证书。
- **律义之界（`独 ⊭`，`Dynamics ⊭ Orientation`）：** Transformer 之所以长出残差、Pre-RMSNorm、多头注意力、MLP 与 Grokking 压缩，全是**动力学事实（`理 ⊢`）**；它们与「应当如何共同选择、如何为不可逆代价负责、如何向生而开」之间隔着不可跨越的 `ParamIndep.cannot_entail` 鸿沟（[`THEWAY.md`](../../../THEWAY.md) 保持零 `lean_anchors`）。
- **依然未知（`unmapped_yet`，`Rule 2`）：**
  1. 真实百亿级多层 Transformer 在非凸 `AdamW` + 连续 Softmax + `RMSNorm` 全耦合下，尚无从初值出发的全局缩放律与 Grokking 动力学闭式推导；
  2. 真实开源大模型上高阶奇偶性（`3-XOR`）在有限样本 LoRA 下的直接训练失败（`EX7_H3`、`CONV2 H3`）尚未经大规模中间 CoT 符号拆解与全注意力长上下文（`K ≥ 64..256`）实证检验；
  3. 缺少独立外部参照物时的授权语义欺骗（`unverifiable_oracle_wall`、`EX8-PARA-UNPARSED`）仍属客观结构边界，需靠多源独立见证与人在环路（HITL）而非单模型内部修补解决。
