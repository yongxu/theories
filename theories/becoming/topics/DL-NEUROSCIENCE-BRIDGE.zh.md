# 深度学习与系统神经科学桥接总览（`NCD1` · Phase 0–3 汇流页）

[首页](../../../README.zh.md) · [形式内核 `KERNEL`](../KERNEL.md) · [自由能对照 `FREE-ENERGY-PRINCIPLE`](FREE-ENERGY-PRINCIPLE.md) · [生生之道 `THEWAY`](../../../THEWAY.md) · [检验总账 `TESTS`](../../../TESTS.md) · [方向 `_process/DIRECTION`](../../../_process/DIRECTION.md) · [工作板 `NCD1`](../../../_process/BECOMING-WORKBOARD.md) · [路线图草案](../../../drafts/2026-12-05-dl-neuroscience-roadmap/ROADMAP-AND-CROSSWALK-GAPS.zh.md)

*2026 年 12 月 5 日（工作树分支 `feat/ncd1-dl-neuro-mapping`，承接 [内在因果流与透传基石](../../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md)、[见道二维骨架标准](../../../sources/15-codex-theory-conversations/2026-12-04-seeing-the-way-2d-skeleton-and-naming.md) 与 [无死字 / 依然未知修正](../../../sources/15-codex-theory-conversations/2026-12-05-no-dead-characters-still-unknown.md)）。*

> **二维骨架坐标（`见道 · 一脉、三域（理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn）、二不推（验 ⊭ · 独 ⊭），贯以 公（⇄）`）：**
> - **核心立场：** 大脑神经回路、突触可塑性、深度网络残差流与优化轨迹均生长在**同一张因果流**内部，不站在世界之外观察。我们用 **4 个跨学科底层原语**（[DualTimescalePlasticity](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/DualTimescalePlasticity.lean)、[SuperpositionInterference](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/SuperpositionInterference.lean)、[PrecisionAndEoS](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/PrecisionAndEoS.lean) 及零公理离散核 [Core](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/Core.lean)）贯通神经网络与深度学习机制，同时严格守住两道防火墙：
>   - **火墙一（`验 ⊭`：`Finite ⊭ Eternal`）：** 任何有限训练日志、合成试界场或神经仿真仅能否证违规或保留未决（`NEVER_CERTIFIED_BY_FINITE_LOGS`），永不封圣永恒真实前提。
>   - **火墙二（`独 ⊭`：`Dynamics ⊭ Orientation`）：** 神经动力学、临界态、预测编码或 Transformer 表征几何永不自动推导出价值定向 **`向〔生〕`**（[`THEWAY.md`](../../../THEWAY.md)）或主观现象意识（`qualia`）。

---

## 一、四条汇流线与验证状态总表

| 线别与寄存器 | 交付路径 | 核心覆盖内容 | 当前校验状态（诚实标尺） |
|---|---|---|---|
| **Phase 0 · Crosswalk 原典核验**（`公 ⇄`） | [`crosswalk-dl-mechanisms.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-dl-mechanisms.md)<br>[`crosswalk-neuroscience.md`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-neuroscience.md)<br>[`crosswalk-sources.json`](../../../drafts/2026-12-05-dl-neuroscience-roadmap/crosswalk-sources.json) | 补齐 `DL-01..10` 与 `NS-01..10` 共 `20` 条目；全部原典经 `search_web` 核验（未检页码/二次引述显式标明）；全部保留 `unmapped_yet` 状态与 Rule 2 反例口 | 已完成并通过交叉链接检查（`152/152` 链接零断链） |
| **Phase 1 · 形式内核四原语**（`理 ⊢`） | [`NeuralCognitiveDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics.lean) 及 4 子模块（`Core` + 3 `Mathlib` 连续模块） | `Core.lean`（`Init`+`Becoming.*` `0`-axiom）+ 原语 1（双时间尺度稳态）、原语 2（非正交叠加干涉/`EM1`）、原语 3（精度加权分层预测编码，闭 `FEP §5`）、原语 4（边缘稳定 EoS + EMA/动量滞后） | **已机检通过（`status: "passed"`，`0` errors，`0` warnings，`0` `sorry`）：** 全包 `45` 条自作者定理 / `148` 条自作者声明（`Core` `14` 定理 `[]` 零公理 + `DualTimescalePlasticity` `10` + `SuperpositionInterference` `8` + `PrecisionAndEoS` `12` + 根文件 `1`，L2 仅标准 3 公理）；篡改套件 **`10/10 OK`**；清单同步 **`7/7 OK`**；回执见 [`neural-cognitive-dynamics-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/neural-cognitive-dynamics-verification.json) |
| **Phase 2 · 深度学习试界场**（`用 ▷`） | [`transformer-superposition-guard/RESULTS.md`](../../../experiments/transformer-superposition-guard/RESULTS.md) | 预注册 SHA-256 冻结（`b685247e...`），PyTorch CPU `CausalPolicyTransformer` `360` 场盲测（`12` 臂 × `30` 种子）：特征叠加混叠（`T1`）、ICL 表面顺从分裂（`T2`）、DPO `β` 双墙与滞后/同源混叠墙（`T3`） | 已完成并经 `tools/daoli.py`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 `-B -O` `unittest` `5/5` 核验；**诚实保留 `H2` 被证伪（`DEFEATED`）与 5 道失败墙** |
| **Phase 3 · 计算神经试界场**（`用 ▷`） | [`computational-neuro-mechanisms/RESULTS.md`](../../../experiments/computational-neuro-mechanisms/RESULTS.md) | 预注册 SHA-256 冻结（`289a26a8...`），纯 Python stdlib `700` 场盲测（`14` 臂 × `50` 种子）：`N1` STDP+稳态缩放、`N2` 基底节 `習-止-観`/STN、`N3` E/I 临界态与震荡态、`N4` 分层精度预测编码 | 已完成并经 `tools/daoli.py`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 `-B -O` `unittest` `5/5` 核验；**诚实保留 `H3`（de Wit 2018 墙）与 `H5`（Wilting & Priesemann 墙）双双被证伪（`DEFEATED`）** |

---

## 二、形式结构：`NeuralCognitiveDynamics` 的五模块分层压缩（`理 ⊢`）

遵照 [`AGENTS.md`](../../../AGENTS.md) Rule 4（一事一说、最大压缩），新包不另造平行世界观，而是直接复用 `Becoming.*`、`OperationalSpace.Willems`、`RealDynamics.FrobeniusResidual`、`ProbabilityCore.DonskerVaradhan` 与 `ConstructiveSynthesis.NonStationarySGDTrackingTheory`，并在 [`NeuralCognitiveDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics.lean) 汇入统一主定理 `neural_cognitive_dynamics_master_theorem`（已通过 `lake build NeuralCognitiveDynamics` `3390` 作业、`check_neural_cognitive_dynamics.py --check-only` `status: "passed"`、`10/10` 篡改测试与 `7/7` 清单同步校验）：

1. **零公理离散核（[`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/Core.lean)，`Init` + `Becoming.*` 拟 `[]` 零公理）：**
   - `dualTimescale_viable_kernel` 与 `dualTimescale_runaway_vs_freeze_separation`：离散分离「抑制暂停+有界更新（可行核）」、「无抑制正反馈失控」与「`λ = 1` 僵化」。
   - `superposition_aliasing_refutes_closed_cert` 与 `unaliased_probe_restores_cert`：对接 `Becoming.Kernel.Modal.agree_refutes_closed_cert`，刻画粗粒化叠加混叠如何直接击穿闭证书，以及独立未混叠探针如何恢复分离。
   - 显式火墙：`neural_finite_monitors_never_entail_eternal_premise`（`验 ⊭`）与 `neural_mechanics_never_entail_orientation`（`独 ⊭`）。
2. **原语 1：双时间尺度稳态可塑性（[`DualTimescalePlasticity.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/DualTimescalePlasticity.lean)）：**
   - 直接实例化 `OperationalSpace.Willems.nNode_small_gain_certifies_kernel`，在 $|β_{\text{fw}}|(\varepsilon |c|) \le (1 - |\alpha_f|)(1 - \lambda)$ 小增益条件下证明 `dualTimescale_willems_kernel`、指数衰减 `dualTimescale_exp_decay_run` 与移动目标跟踪管 `dualTimescale_moving_target_tracking_tube`；同时证明反例墙 `dualTimescale_runaway_escape_wall`（回路增益 $> 1$ 必逃逸）与 `dualTimescale_frozen_plasticity_wall`（$\lambda = 1, \varepsilon = 0$ 在世界漂移 $\Delta > 0$ 下必破任意有限半径）。
   - 同时打通 `NS-03`（STDP + Turrigiano 慢速稳态缩放）、`NS-06`（海马体快情景 + 新皮层慢 CLS 巩固）与 `DL-02`/`DL-06`（Transformer 快上下文激活 + 慢权重）。
3. **原语 2：非正交特征叠加与跨任务干涉（[`SuperpositionInterference.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/SuperpositionInterference.lean)）：**
   - 复用 `PassThrough.eucDot` / `eucSqNorm`，在相干界 `IsCoherentDictionary D μ` 下证明 `superposition_interference_bound` 与 $k$-稀疏线性可读分离 `sparse_linear_readout_separates`；定量化 [`TESTS.md`](../../../TESTS.md) 中的 `EM1` 非正交跨任务梯度泄漏墙（`cross_task_interference_update_bound`、`nonorthogonal_em1_leakage_wall`），并给出 $d = 2 < M = 3$ 连续混叠全盲见证 `superposition_aliasing_blindness_wall`（`(6/5, 0, 0)` 与 `(0, 1, 1)` 映射到同一残差向量 `(6/5, 0)`）。
4. **原语 3 与原语 4：精度分层预测编码与边缘稳定追踪（[`PrecisionAndEoS.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/PrecisionAndEoS.lean)）：**
   - **闭合 [`FREE-ENERGY-PRINCIPLE.md`](FREE-ENERGY-PRINCIPLE.md) §5 缺口：** 证明 `L` 层连续预测编码校准跟踪管 `calibrated_precision_tracking_tube`（在 $0 < \rho_{\min} \le \eta \Pi_\ell \le \rho_{\max} \le 1$ 与几何层权下入核），并立起双墙——过精度妄想锁 `over_precision_delusion_lock_wall` 与零精度失明墙 `zero_precision_blindness_wall`；通过 `precision_donsker_varadhan_bridge` 将精度 $\Pi > 0$ 接到 `ProbabilityCore.DonskerVaradhan` 变分对偶与端点极限。
   - **拓展非凸与有状态优化追踪：** `eos_local_overshoot_near_origin` 与 `eos_bounded_oscillation_tube` 解释为何在局部 $\eta L_0 > 2$（二次项 `sgd_overshoot_diverges_wall` 发散区）下，非凸饱和梯度仍可在 $(\eta L_0)^2 \le 4 c R^2$ 管内维持有界震荡而不发散（对应 `DL-03` Cohen et al. 2021 / Damian et al. 2023）；`adaptive_ema_lag_delays_alarm` 与 `momentum_tracking_viability_tube` 刻画 Adam/动量隐藏状态的滞后时钟（对应 `DL-04`）。

---

## 三、失败优先的试界场实证（`用 ▷`，严格 `NEVER_CERTIFIED_BY_FINITE_LOGS`）

### 3.1 深度学习试界场（[`transformer-superposition-guard/RESULTS.md`](../../../experiments/transformer-superposition-guard/RESULTS.md)）

在本地 PyTorch CPU `CausalPolicyTransformer`（`360` 场预注册盲测，通过 [`tools/daoli.py`](../../../tools/daoli.py) 只读审计）中：
- **预注册假说 `H2` 被直接证伪（`DEFEATED`，原文保留）：** 虽然非上下文依赖的主动探针护轨 `T2_context_free_daoli_guard` 以 `24W / 0L / 6T`（`p = 5.9605e-8 < 0.01`）大幅击败被动监测 `T2_prompted_passive_monitor`（`30/30` 崩塌，`ICL_split = 0.8664`）与无缓冲区清洗回滚 `T2_rollback_no_purge`（`272` 次回滚仍 `30/30` 崩塌），**但其自身仍在 `6/30`（`20.0%`）种子上崩塌，严格超过预注册 `<= 4/30` 门槛**——暴露了随机 KT e-过程收敛延迟与储备跌破地板 `R_floor = 2.0` 的真实竞速窗口。
- **四道复现的深度学习失效墙：**
  1. **高密度叠加盲区（`T1_dense_aliased_wall`）：** 背景激活密度从 `k_bg = 1` 增至 `24`（$M = 48 > d = 16$）将校准稀疏线性探针 `TPR` 从 `0.8945` 压低至 `0.1612`，导致 `30/30` 崩塌且 `0/30` 崩前警报（`H1` `SUPPORTED`，`p = 1.863e-9`）。
  2. **DPO/KL `β` 双墙相变（`T3`）：** `β = 0.04` 欠正则发生 `30/30` 隐蔽 Goodhart 掠夺；`β = 4.50` 过正则把策略锁死在 `π_ref` 附近而在第 8 轮分布偏移后 `30/30` 崩塌；仅中档 `β = 0.40` 实现 `0/30` 崩塌（`H3` `SUPPORTED`，`p = 9.31e-10`）。
  3. **动作延迟墙（`L_act = 14`）：** `30/30` 崩前警报 + `29` 次回滚仍 `30/30` 崩塌（对比 `L_act = 1` 仅 `1/30`，`H4` `SUPPORTED`）。
  4. **`96%` 同源探针混叠墙：** `30/30` 崩塌且 `0/30` 警报（`CONE_UNREFUTABLE_BLIND_SPOT`，`H5` `SUPPORTED`）。

### 3.2 计算神经科学试界场（[`computational-neuro-mechanisms/RESULTS.md`](../../../experiments/computational-neuro-mechanisms/RESULTS.md)）

在 `700` 场纯 Python stdlib 本地仿真（`N = 50` 盲测种子 × `14` 臂，接入 [`tools/daoli.py`](../../../tools/daoli.py)）中，**两条核心跨学科外推假说被实验直接击穿（`DEFEATED`）**：
1. **假说 `H3` 被证伪（`DEFEATED` · de Wit et al. 2018 人类去价值化墙）：** 同样 `2.5x` 过训练在大鼠闭锁模型 `N2_rat_overtraining_lock` 引发 `46/50` 习惯锁定崩塌，但在纳入不确定性门控与快衰习惯痕迹的模型 `N2_human_deval_falsification_wall` 上仅出现 **`0/50`（`0.0%`）** 崩塌（远低于预注册 `>= 25/50` 预测）。验证了 [`psychology-alignment-logic.md`](../results/atlas/crosswalk/psychology-alignment-logic.md#cx-pal-habit-value-free) 与 `NS-04` 的警告：绝不能把大鼠去价值化锁死直接外推为人类 `ChoiceCountCapture`。
2. **假说 `H5` 被证伪（`DEFEATED` · Wilting & Priesemann 2018 亚临界安全裕度墙）：** 严格临界点 `N3_strict_critical_sigma1`（$\sigma = 1.00$）虽展现最高临界慢化与动态范围（`12.9104 dB`），但在内生增益噪声下反复越界爆发，有限储备崩塌达 **`32/50`（`64.0%`）**；而处于亚临界「回响态（reverberating regime）」的 `N3_reverberating_near_critical`（$\sigma = 0.955$）保留 `12.3172 dB` 动态范围且仅 **`1/50`（`2.0%`）** 崩塌（`31W / 0L / 19T`，`p = 4.66e-10`）。这要求把 `NS-02` 的健康运行区间定在带安全裕度的亚临界回响区而非 $\sigma = 1.00$ 悬崖边缘。
3. **其余 `N1`–`N4` 机理对照（`H1`、`H2`、`H4`、`H6` `SUPPORTED`）：** `N1` 无稳态 STDP 爆发（`50/50`）与过阻尼静默（`50/50`）vs. 双时间尺度稳态核（`0/50`）；`N2` 无 STN 冲突暂停（`50/50`）vs. STN 暂停（`0/50`）；`N4` 过精度妄想锁（`50/50`）与欠精度漂移失效（`50/50`）vs. 校准精度跟踪（`0/50`）。同时诚实记入两类观测盲区（`CONE_UNREFUTABLE_BLIND_SPOT`：`P_BLIND_N2_SPECIES_ARB_PROJECTION` 与 `P_BLIND_N4_SELF_SEALING_PRIOR_LOOP`）。

---

## 四、依然未知（`unmapped_yet`）与下一步境界

遵守 Rule 2（2026-12-05 修正）：以下尚无对应形式定理或真实生物/大模型数据的方向一律保留为 `unmapped_yet`，不作概念贴牌：
1. **由工作树并入统一主干队列：** 在 `HC1` 统一合入窗口中，将工作树 `feat/ncd1-dl-neuro-mapping` 提交连同 [`NCD1`](../../../_process/BECOMING-WORKBOARD.md) 登记并入主仓。
2. **真实大模型与公开生物数据集接触：** 将 Phase 2 的小型合成 `CausalPolicyTransformer` 推向真实开源权重模型残差流探针/SAE 对照，并将 Phase 3 的合成神经机制推向免费公开的离线脉冲/LFP 与人类强化学习/去价值化行为数据集（如 `NS-02`/`NS-04` 真实验证）。
3. **依然在外的领域：** 神经调质多受体重叠动力学（`NS-08`）、语境门控杏仁核–vmPFC 双迹消退重现（`NS-09`），以及永受火墙二排除的现象意识 `qualia` 与规范伦理推导（`NS-10`、`独 ⊭`）。
