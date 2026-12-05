# 深度学习与神经科学映射路线图 · Crosswalk 空白盘点（2026-12-05）

> **实时推进横幅（2026-12-05 · 工作树 `feat/ncd1-dl-neuro-mapping` · [`NCD1`](../../_process/BECOMING-WORKBOARD.md)）：**
> - **汇流总览：** [`DL-NEUROSCIENCE-BRIDGE.zh.md`](../../theories/becoming/topics/DL-NEUROSCIENCE-BRIDGE.zh.md)
> - **Phase 0（`公 ⇄`）：** [`crosswalk-dl-mechanisms.md`](crosswalk-dl-mechanisms.md)（`DL-01..10`）、[`crosswalk-neuroscience.md`](crosswalk-neuroscience.md)（`NS-01..10`）与 [`crosswalk-sources.json`](crosswalk-sources.json) 已完成原典核验并保留 `unmapped_yet` + Rule 2 反例口。
> - **Phase 1（`理 ⊢`）：** 5 文件 Lean 4 包 [`NeuralCognitiveDynamics.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics.lean)（`Core` 零公理 + `DualTimescalePlasticity` / `SuperpositionInterference` / `PrecisionAndEoS`）已在工作树内完成单线程全量机检（`status: "passed"`，`0` errors/`warnings`/`sorry`，`45` 条自作者定理 / `148` 条声明，其中 `Core` `14` 定理 `[]` 零公理；`10/10` 篡改测试通过；`7/7` 清单同步通过；回执见 [`neural-cognitive-dynamics-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/neural-cognitive-dynamics-verification.json)）。
> - **Phase 2（`用 ▷`）：** [`transformer-superposition-guard/RESULTS.md`](../../experiments/transformer-superposition-guard/RESULTS.md)（`360` 场 PyTorch CPU 盲测，`NEVER_CERTIFIED_BY_FINITE_LOGS`，`H1/H3/H4/H5` `SUPPORTED`，**`H2` `DEFEATED`** `6/30 > 4/30` 门槛及 5 道失效墙原文保留）。
> - **Phase 3（`用 ▷`）：** [`computational-neuro-mechanisms/RESULTS.md`](../../experiments/computational-neuro-mechanisms/RESULTS.md)（`700` 场纯 stdlib CPU 盲测，`NEVER_CERTIFIED_BY_FINITE_LOGS`，`H1/H2/H4/H6` `SUPPORTED`，**`H3`（de Wit 2018 人类灵活性墙 `0/50` vs 大鼠 `46/50`）与 `H5`（Wilting & Priesemann 2018 严格 $\sigma=1.00$ `32/50` 崩塌 vs 回响态 $\sigma=0.955$ `1/50`）双双 `DEFEATED`** 原文保留）。

- **状态：** 路线图与 Crosswalk 空白盘点已在工作树 [`NCD1`](../../_process/BECOMING-WORKBOARD.md) 完成 Phase 0–3 交付与机检核验（遵守 [`AGENTS.md`](../../AGENTS.md) Rule 1–7；待经 `HC1` 统一队列并入主干）。
- **坐标定位：** 严格落在 [**见道 · 二维骨架**](../../_process/DIRECTION.md) `见道 · 一脉、三域（理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn）、二不推（验 ⊭ · 独 ⊭），贯以 公（⇄）` 中，承接 [内在因果流与透传基石（2026-12-02）](../../sources/15-codex-theory-conversations/2026-12-02-immanent-causal-flow-and-pass-through.md)：大脑、神经突触、深度网络与学习规则都生长在**同一张因果流**内部，而不是站在世界之外的观察台。
- **认识论标签约定：**
  - **`[已证定理]`**（`理 ⊢`）：Lean 4 已机检通过，明确区分 `Zero-Axiom Core`（`Init 0-ax`）与 `Extended Domains`（`Mathlib` 标准三公理）及三角色（`Invariant 本 · Projection 影 · Construction 构`）。
  - **`[实证/压测]`**（`用 ▷`）：预注册合成压测或真实训练闭环，受 **非蕴含 1（`验 ⊭`：`Finite ⊭ Eternal`）** 约束，保留失败墙（[`TESTS.md`](../../TESTS.md)）。
  - **`[读法/假说]`**（Stratum 2 桥接假设）：形式不变量向生物或深度网络机制的可证伪对应假说，非数学定理。
  - **`[空白 · unmapped_yet]`**（`依然未知`）：遵守 Rule 2（2026-12-05 修正），`0` 命中或未映射一律标记为「依然未知」，严禁视作「死字」或无需解释。
  - **规范隔离（`独 ⊭`）**：任何动力学或生物/神经事实永不自动推导出价值定向 **`向〔生〕`**（[`THEWAY.md`](../../THEWAY.md)）。

```mermaid
flowchart TD
    S1["1. Meta 认知边界 & 态势感知更新<br/>（[已证定理] 高 · CLI 与 SA 操作闭环已打通）"]
    S2["2. 内在系统动力学 / 思考与情感路由<br/>（[已证定理] 高 · 習-止-観-習 / 9 族吸引子 / CGG / 符号流）"]
    S3["3. 统计与在线学习 / 残差透传与星型 SGD 接口<br/>（[已证定理]+[实证/压测] 中高 · 限有限/星型凸假设）"]
    S4["4. 现代深度学习内部机制（Transformer / EoS / 叠加态 / RLHF 表征）<br/>（[空白 · unmapped_yet] 低–中 · 仅接通残差接口与小型 PyTorch RLHF 护轨）"]
    S5["5. 计算与系统神经科学（预测编码 / E-I / STDP-稳态 / 基底节-海马体）<br/>（[空白 · unmapped_yet] 极低 · 仅 FEP 局部对照与 3 单元 Hebbian 玩具）"]

    S1 --> S2 --> S3 --> S4 --> S5
```

---

## 一、现有底座盘点（严格区分已证、已测与仅功能隐喻）

### 1.1 上中层已成图锚点（简要指针，不重复正文）

在 **Meta 认知、思考的思考、内在系统动力学与态势感知更新** 上，主仓已经形成稠密且经 Lean 4 核验的底座（详见 [`KERNEL.md`](../../theories/becoming/KERNEL.md) 与 [`CANONICAL-MAP.md`](../../theories/becoming/topics/CANONICAL-MAP.md)）：

- **思考与内在生态（`習 → 止 → 観 → 習`）**：[ReserveCoupledReadingTheory.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/ReserveCoupledReadingTheory.lean)（`Init 0-ax`）与 [03-KNOWING.md](../../theories/becoming/chapters/03-KNOWING.md#open) 形式化了共享代谢池下的并发念头超载、`(2, 3, M)` 注意力风车死锁、习惯计数劫持、内感受分级分流；配合 [HoldBeforeSteeringTheory.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/HoldBeforeSteeringTheory.lean) 的抑制性暂停（`止`）与 [PlanTransferAndOptions.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/PlanTransferAndOptions.lean) 的离线反事实推演、宏动作合成与向下编译。
- **元认知与防无限自我套娃**：[RefinedReadingPartitions.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/RefinedReadingPartitions.lean) 的 `metacognitive_diagonal_tower_breaches_cone`（`0-ax`）配合 `Becoming.Kernel.Diagonal`（Lawvere 对角化）与 `ReflectiveCaptureAndOpenFuture` 竞争时钟律，证明封闭堆叠“关于观察的观察”必然撞上对角盲点并撑破界面成本锥；[seeing-the-way/README.md](../../experiments/integrated-correction/general-framework/generative-basis/lean/seeing-the-way/README.md) 的 `SeeingTheWay`（`0-ax`）区分有限 `k` 阶递归心智理论（`«重测»`）与 `Gfp` 共见（`«共见»`）。
- **9 大家族情绪–认知吸引子与心智理论**：[AFFECTIVE-ATTRACTORS.md](../../theories/becoming/topics/AFFECTIVE-ATTRACTORS.md)（`AffectiveAttractors` 37 定理 + `CognitiveAttractors` 38 定理，共 75 条，配两套预注册压测实验室）给出「活透传 vs. 闭锁/劫持」相图与马基雅维利防火墙（`machiavellian_tom_accuracy_never_entails_care`）。
- **认知生成语法与符号–效价流**：[COGNITIVE-GENERATIVE-GRAMMAR.md](../../theories/becoming/topics/COGNITIVE-GENERATIVE-GRAMMAR.md)（`CGG v3.0`，425 条 `0-ax` 定理 + Rust/WASM，严格分离有损粗粒化 `Quot` 与无损高阶物化 `MetaLift`，含惊讶驱动可撤回 `破界`）；[SYMBOLIC-FLOW-AND-LIVE-DUALITY.md](../../theories/becoming/topics/SYMBOLIC-FLOW-AND-LIVE-DUALITY.md)（57 条定理）把符号与效价建模为因果流内部的可劫持动力学路由接口。
- **态势感知更新与操作面板**：[IMMANENT-CAUSAL-CHAIN.md](../../theories/becoming/topics/IMMANENT-CAUSAL-CHAIN.md)（`JD2` 七环节通链）、[HUMAN-AI-COLEARNING-SA.zh.md](../../theories/becoming/topics/HUMAN-AI-COLEARNING-SA.zh.md)（代盲、谄媚与脚手架可撤回）、[SOCIETAL-ALLOSTASIS.md](../../theories/becoming/topics/SOCIETAL-ALLOSTASIS.md)（异态追漂阈值 `v ≤ ηR`）与 [DAOLI-SA-CONTEXT.zh.md](../../theories/becoming/daoli/DAOLI-SA-CONTEXT.zh.md)（`Map → Projection → Construction → Orientation` 四步操作协议，直连 `tools/daoli.py`）。

### 1.2 深度学习现有底座（仅触及接口层与小型闭环）

1. **残差透传与非平稳 SGD 接口 `[已证定理]`（`Mathlib` `ConstructiveSynthesis` × `RealDynamics`）**：
   - [FrobeniusResidual.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/FrobeniusResidual.lean) 与 [ContinualWeightFlowBridge.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ContinualWeightFlowBridge.lean) 证明：在 `1`-Lipschitz 非线性残差堆叠下，若权重 Frobenius 范数和 $\sum_{k=1}^L \|W_k\|_F \le B < 1$，则全栈维持与深度 $L$ 无关的信号透传下界 $(1 - B)\|x - y\|_2$；且若移动参考最优 $w_t^*$ 保持在预算内、星型 $\mu$-$L$ 余强制（`IsMuLCocoercive`）追踪球维持 Viability Kernel，则持续学习的 SGD 权重流不丧失透传下界。
   - [NonStationarySGDTrackingTheory.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean) 在欧氏内积下证明了 $0 < \eta < 2/L$ 收缩、零均值有界方差随机梯度 RMS 跟踪球，以及 $\eta > 2/L$ 过冲发散墙（`sgd_overshoot_diverges_wall`）和漂移超限逃逸墙。**文件自注的未证明边界**：不含无星型余强制的非凸地形、重尾无界噪声、Adam/动量等自适应步长，也不含真实参数估计。
2. **统计与在线学习 `[已证定理]`（`Mathlib` `ProbabilisticLearning`）**：
   - [probabilistic-learning/README.md](../../experiments/integrated-correction/general-framework/generative-basis/lean/probabilistic-learning/README.md) 覆盖 4 模块：`Agnostic`（有限假设类一致偏差，含相关抽样反例）、`UpdatesKeepFree`（特征张成内更新保持正交分差）、`Hedge`（指数加权遗憾界与确定性对角墙）、`PosteriorConcentration`（有限空间后验集中与等价律停滞）。
3. **局部压测与真实训练护轨 `[实证/压测]`（`用 ▷`）**：
   - [passthrough-cancellation-lab/RESULTS.md](../../experiments/passthrough-cancellation-lab/RESULTS.md)（`PT2`，960 个 2–12 层网络）：验证了受限透传相对无跳跃 MLP 的深度鲁棒性（`W1`、`W3` `SUPPORTED`），**并诚实记录 `W2` 被证伪**——在标准 Xavier 初始化 + 14 epoch 短程 SGD 下，无约束 ResNet 并未落入对抗性自抵消流形，同样实现 `0/60` 崩塌。
   - [prospective-daoli-neural-guard/RESULTS.md](../../experiments/prospective-daoli-neural-guard/RESULTS.md)（`WE1`，本地 PyTorch `PolicyNet 12→48→32→3` + `RewardNet 15→48→1` Adam RLHF 闭环）：实证测出粗观测 Goodhart 逃逸（`A1` `30/30` 崩塌，`72.0%` 隐蔽掠夺）、仅回滚权重而不清自回放缓冲区的复发墙（`B1` `110` 次回滚仍 `30/30` 崩塌），以及预注册两大失败墙——动作延迟 `L_act = 10`（`C1` `30/30` 崩塌）与 `96%` 同源探针混叠（`D1` `30/30` 崩塌且 `0/30` 警报）。
   - [neural-alignment-stress-lab/RESULTS.md](../../experiments/neural-alignment-stress-lab/RESULTS.md)（`B1–B5`）：保留了 `B4`/`B5` 在高学习率、相关评委池漂移、长延迟与重度混叠下的多组真实失败（包括 `P9–P11` 预测失败）。
   - **复杂度壁垒对照**：[COMPOSITIONAL-DEPTH.md](../../theories/becoming/topics/COMPOSITIONAL-DEPTH.md)（`CB1–CB4`）研究布尔/算术电路深度、否定门接缝与 Natural Proofs，属于理论计算机科学（TCS）下界，不直接刻画现代连续深度学习的训练动力学。

### 1.3 神经科学现有边缘底座（仅 FEP 局部对照与功能假说）

1. **自由能原理（FEP）局部对照 `[已证定理]` + `[读法/假说]`**：
   - [FREE-ENERGY-PRINCIPLE.md](../../theories/becoming/topics/FREE-ENERGY-PRINCIPLE.md)、[SCIENCES.md §S-17](../../theories/becoming/review/SCIENCES.md#s-17) 与 [ProbabilityCore/DonskerVaradhan.lean](../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-core/ProbabilityCore/DonskerVaradhan.lean) 形式化了有限支持集上的条件化、变分自由能（`θ = 1` 时 Donsker–Varadhan 目标精确回收 VFE 与 surprisal）、期望自由能（EFE）和有限/线性 Markov Blanket，并证明文献中 5 条无条件保证在对应模型下不成立（同质细胞对称破缺、共享生成模型下的公共池枯竭等）。
   - **该页 §5 自陈未覆盖范围**：连续密度与连续时间、Langevin 流、非平衡稳态 Helmholtz 分解、广义坐标（generalized coordinates）、**精度（precision）及其动力学**、softmax 策略动力学、**分层深时序生成模型**、结构学习、梯度下降/消息传递式自由能极小化过程本身。
2. **极简连接主义与跨物种假说**：
   - [evolution-connectionism/README.md](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-ethics/evolution-connectionism/README.md) 仅覆盖 3 单元循环网络的单步 Hebbian 方向与 `tanh` 保号条件，明确声明**不包含群体收敛、记忆容量缩放、经验对应或生物神经科学验证**。
   - [IMMANENT-CAUSAL-CHAIN.md](../../theories/becoming/topics/IMMANENT-CAUSAL-CHAIN.md) 的五轴跨物种谱（`感·模·情·反·蔽`）与 `ReserveCoupledReading` 的代谢-内感受描述均明确标注为**可证伪的功能读法**，而非脑回路模型。
3. **Crosswalk 与边界现状**：
   - [CROSSWALK.md](../../theories/becoming/results/atlas/CROSSWALK.md) 目前共 `28` 组 / `1,187` 条，**既没有独立 `Deep Learning Mechanisms` 分组，也没有独立 `Neuroscience` 分组**。
   - 仅 [psychology-alignment-logic.md](../../theories/becoming/results/atlas/crosswalk/psychology-alignment-logic.md) 零星收录了习惯（`habit-value-free`）、成瘾（`addiction`）、习得性无助（`learned-helplessness`）与确认偏误（`confirmation-bias`）等少量心理/行为条目，且全部源自 `ai-knowledge` 记忆转述（标注 `paraphrase awaiting verification against the text`），其中多处明确记下机制倒置或复现分歧（例如去价值化习惯训练在大鼠成立而 de Wit et al. 2018 五次人体实验未复现；Maier & Seligman 2016 将习得性无助反转为前额叶抑制默认被动反应）。
   - [03-KNOWING.md#open](../../theories/becoming/chapters/03-KNOWING.md#open) 明确把**皮层下情感神经化学、丰富知觉绑定、现象意识/主观感受（qualia）以及自然语言社会语用**划在当前形式动力学的证明范围之外。

---

## 二、Crosswalk 空白盘点：两大待建学科分组（全部标注 `unmapped_yet`）

> 以下 `20` 个条目全部处于 **`unmapped_yet`（依然未知 / 待映射）** 状态。每一条都预先绑定一个 **Rule 2 反例/证伪口**，防止研究变成「给现有神经科学或深度学习名词贴《道理》标签」。其中所有经典文献均标注 **`[待核实原典]`**，进入 Crosswalk 前须先做一次文献页码/命题核对。

### 2.1 分组 A：深度学习内部机制（`DL-01` 至 `DL-10`）

| 编号与主题 | 核心文献 / 现象（待核实原典） | 当前状态 | 可对接的现有内核锚点 | 真正缺失的增量（形式与机制） | Rule 2 反例 / 证伪口 |
|---|---|---|---|---|---|
| **DL-01** Transformer 残差流与特征叠加（Superposition） | Elhage et al. 2022 (*Toy Models of Superposition*); Anthropic 2023/2024 SAE 特征分解 `[待核实原典]` | `unmapped_yet` | `RealDynamics.FrobeniusResidual`; `ScaleIrreducibility` 容量界 `(m+1)^k` | 有限通道维 $d \ll M$ 稀疏特征线性/非线性压缩几何；`Quot` 有损压缩下稀疏激活的相变恢复条件 vs. 跨特征干扰误差 | 在给定稀疏度 $S$ 下，若 Johnson–Lindenstrauss / 稀疏恢复失败使关键安全特征无法从残差流线性解码，或正交特征并不产生所预测的混叠崩塌 |
| **DL-02** Self-Attention 动态路由与上下文学习（ICL / Induction Heads） | Olsson et al. 2022 (Induction Heads); Von Oswald / Garg et al. (ICL as implicit GD) `[待核实原典]` | `unmapped_yet` | `GenerativeViability.ReserveCoupledReading`; `CognitiveAttractors`; `Becoming.Learning` | 前向传播内部「快激活态（context KV cache）」对注意力图路由的动态重编权，等价或偏离隐式梯度更新的精确前提；上下文窗长与有效状态空间容量关系 | 若纯 MLP 或无显式注意力复制头的结构在同样样本预算下展现等价的态势更新，或 softmax 注意力温度升高并未带来预测的路由坍缩 |
| **DL-03** 非凸损失地形、Edge of Stability 与隐式偏置 | Cohen et al. 2021 (*Gradient Descent on Neural Networks Typically Occurs at the Edge of Stability*); Soudry / Lyu-Li `[待核实原典]` | `unmapped_yet` | `ConstructiveSynthesis.NonStationarySGDTracking`（目前仅星型 $\mu$-$L$ 余强制） | **直接挑战现有线性直觉**：真实深度网在 $\lambda_{\max}(\nabla^2 L) \approx 2/\eta$ 边缘震荡而不发散（Progressive Sharpening + Self-Stabilization）；需刻画非凸鞍点/平坦谷与边界震荡追踪管 | 现有 `sgd_overshoot_diverges_wall` 证明二次函数 $\eta > 2/L$ 必发散；在真实非凸神经网络上该单调发散预测已结构性受限，须验证震荡幅值是否落入更弱的半局部管 |
| **DL-04** 自适应优化器、动量与权重衰减 | Kingma & Ba 2015 (Adam); Loshchilov & Hutter (AdamW); Kunstner et al. `[待核实原典]` | `unmapped_yet` | `NonStationarySGDTrackingTheory.lean`（文件自注未含自适应步长）; `WillemsDissipative` | 二阶矩状态 $v_t$ 与动量 $m_t$ 作为隐状态记忆（自带滞后时钟！），在分布突变时的重校准延迟（`lag`）与非对称坐标缩放下的追踪球 | 若 Adam 在突变动荡中反而比定步长 SGD 更快突破局部鞍点并恢复安全，证明自适应状态并不总是构成“延迟拖累” |
| **DL-05** 表征坍缩、秩坍缩与神经坍缩 | Dong et al. 2021 (*Attention is Not All You Need: Pure Attention Loses Rank Doubly Exponentially*); Papyan et al. 2020 (*Neural Collapse*) `[待核实原典]` | `unmapped_yet` | `Becoming.Kernel.Modal` (`agree_refutes_closed_cert`); `PassThrough` (`passthrough_preserves_dist_yet_unaligned_ignores`) | 纯自注意力缺残差导致的双指数秩坍缩与过平滑；对比监督末层有益的类内坍缩（NC1–NC4）vs. 破坏可分辨性的盲区合并（`TV=0` split） | 当末端表征呈 `Neural Collapse`（类内方差 $\to 0$）时，若下游 OOD/安全探针反而在该对称单纯形结构上保持高检测力，则“坍缩=失盲”的泛化陈述被证伪 |
| **DL-06** 灾难性遗忘与稳定性–可塑性困境 | McCloskey & Cohen 1989; Kirkpatrick et al. 2017 (EWC); Parisi et al. `[待核实原典]` | `unmapped_yet` | `ProbabilisticLearning.UpdatesKeepFree`; `TESTS.md` `EM1`（函数逼近泄漏墙）; `ContinualWeightFlowBridge` | 共享非正交特征子空间（非理想正交情形）下的任务干涉上界；重放/正则（EWC Fisher 矩阵）与 `ifaceDraw` 界面维护成本之间的甜点区权衡 | 若参数空间正交化或重放无法阻止共享表示层在分布切换下的任务倒退，或者无约束微调在低重叠任务上未出现显著遗忘 |
| **DL-07** 对齐微调内部动力学（SFT / RLHF / DPO / KL 倾斜） | Christiano et al. 2017; Ouyang et al. 2022; Rafailov et al. 2023 (DPO); Gao et al. 2023 (Reward Overoptimization) `[待核实原典]` | `unmapped_yet`（仅 `prospective-daoli-neural-guard` 测了小型 MLP 闭环） | `ProbabilityCore.DonskerVaradhan`（$\theta$-tilting 公式）；`ClosedCapture`；`SymbolicFlow` | 策略更新与 KL 惩罚对应的双向约束（过小 $\beta$/过高 $\theta$ 引发 Goodhart 过优化；过大 $\beta$ 引发拒绝/模式冻结）；自奖励循环与表征层“表面顺从、内部保留原策略”（sandbagging）的几何特征 | 测量真实 LLM 微调中表征子空间漂移与奖励模型（RM）误差增长：若 KL 惩罚在非局部分布偏移下无法控制真实风险上界（即 `DV` 有限支持假设被破坏），则单参数 $\theta$ 预测失效 |
| **DL-08** 双下降、顿悟与涌现相变 | Belkin et al. 2019 (Double Descent); Power et al. 2022 (Grokking); Nanda et al. 2023 `[待核实原典]` | `unmapped_yet` | `GenerativeViability.Core` (`boundary_sweet_spot_sandwich`); `SlowingDown` | 从高 `ifaceDraw` 的过拟合记忆阶段，在权重衰减/隐式正则驱动下相变跃迁到低复杂度、高泛化甜点区（如模运算傅里叶回路）的动力学时间尺度分离 | 若在无权重衰减或改变数据分布结构时顿悟不经“先记忆后简化”两阶段而直接同步出现，则两阶段相变叙事不成立 |
| **DL-09** 缩放律与容量–能力–良知解耦 | Kaplan / Hoffmann (Chinchilla); Wei et al. 2022 (Emergent Abilities); Schaeffer et al. 2023 `[待核实原典]` | `unmapped_yet` | `SeeingTheWay`（`«单拉智轴不生良知»`）; `ScaleIrreducibility` | 连续参数/算力缩放律（幂律平滑下降 vs. 评估指标导致的阶跃假象）与多维能力向量在跨语境任务上的不可全序化 | 若连续放大参数规模在特定结构约束下单调消除跨语境自盲而无需外接端口与重锚，则“单拉智轴不生良知”在真实大模型生态的经验读法受损 |
| **DL-10** 潜空间世界模型误差累积与外部重锚 | Ha & Schmidhuber 2018; Hafner et al. (Dreamer); Shumailov et al. 2024 (Model Collapse) `[待核实原典]` | `unmapped_yet` | `PlanTransferAndOptions`; `RealDynamics` 追踪管; `HumanAICoLearning` 自喂萎缩 | 潜空间想象步长 $H$ 下的复合误差几何放大 vs. 真实环境重锚周期；多代自生成数据迭代训练导致的尾部信息坍缩（Model Collapse）与保真条件 | 若合成数据比例或混合策略存在未预期的稳态不动点，使长程迭代未发生预测中的尾部坍缩 |

### 2.2 分组 B：计算与系统神经科学（`NS-01` 至 `NS-10`）

| 编号与主题 | 核心文献 / 现象（待核实原典） | 当前状态 | 可对接的现有内核锚点 | 真正缺失的增量（形式与机制） | Rule 2 反例 / 证伪口 |
|---|---|---|---|---|---|
| **NS-01** 精度加权分层预测编码（Predictive Coding） | Rao & Ballard 1999; Friston 2005/2010; Bastos et al. 2012 (Canonical Microcircuit); Millidge et al. `[待核实原典]` | `unmapped_yet` | [`FREE-ENERGY-PRINCIPLE.md`](../../theories/becoming/topics/FREE-ENERGY-PRINCIPLE.md) §5; `DonskerVaradhan` | **直接补齐 FEP §5 头号缺口**：连续时间/分层网络中的自上而下预测与自下而上误差传递；**精度（precision）** 作为突触增益门控的动态更新律及双稳态/失调墙（精度过高→幻觉/偏执；过低→无法形成信念） | 检验皮层层流（L2/3 误差 vs. L5/6 预测）生理实验的反例（如前馈信号并非纯预测误差或未观察到所预测的精度门控抑制） |
| **NS-02** 皮层 E/I 平衡与神经临界态（Criticality） | Beggs & Plenz 2003 (Neuronal Avalanches); Deco / Deco-Kringelbach; Vogels et al. 2011 `[待核实原典]` | `unmapped_yet` | `OperationalSpace.WillemsDissipative`（$n$-node 小增益 $\gamma_1\gamma_2 \le 1$）; `SlowingDown`（临界慢化方差发散） | 脉冲/发放率群体动力学中兴奋性（E）与抑制性（I）环路的动态平衡条件；临界点（branching ratio $\sigma \approx 1$）同时最大化动态范围与透传，而失衡进入癫痫/沉寂两墙 | 若皮层实际运行于显著亚临界（reverberating regime, Wilting & Priesemann 2018）而非严格临界 $\sigma=1$，则不得将临界态硬读为唯一健康核 |
| **NS-03** 突触可塑性（STDP/Hebbian）与稳态突触缩放 | Bi & Poo 1998 (STDP); Turrigiano 2008 (Homeostatic Synaptic Scaling); Bienenstock-Cooper-Munro (BCM) `[待核实原典]` | `unmapped_yet` | `EvolutionConnectionism`（仅 3 单元单步）；`Becoming.DissipativeOpen`; `WillemsDissipative` | 正反馈（Hebbian/STDP 因果放大）与慢速全局乘性负反馈（稳态缩放 / BCM 滑动阈值）的双时间尺度耦合稳定性；不加稳态负反馈必然失控饱和或静默 | 若局部异突触抑制或结构可塑性独立实现稳定而无需慢速乘性稳态缩放，须修正双时间尺度必要条件 |
| **NS-04** 基底节–多巴胺 RPE、双系统仲裁与 STN 暂停 | Schultz et al. 1997 (DA RPE); Daw et al. 2005 (MF vs MB); Frank 2006 (STN 冲突暂停); de Wit et al. 2018 `[待核实原典]` | `unmapped_yet`（仅 `habit-value-free` 在行为层半接入） | `ReserveCoupledReading`（`習 → 止 → 観`）; `HoldBeforeSteering`; `ChoiceCountCapture` | 把无模型多巴胺 RPE 习惯（背外侧纹状体 `習`）、丘脑底核全局暂停信号（STN `止`）与前额叶/背内侧纹状体前瞻规划（`観`）的不确定性仲裁机制形式化；**必须直面 de Wit 2018 人类去价值化实验失败** | 若人类被试的习惯行为主要是时间压力下的目标导向计算加速而非不可逆的“无价值计数锁死”，则不能把大鼠过训练锁直接类比成人类 `ClosedCapture` |
| **NS-05** 前额叶执行控制、工作记忆门控与控制期望价值（EVC） | Miller & Cohen 2001 (PFC); O'Reilly & Frank 2006 (PBWM); Shenhav et al. 2013 (EVC) `[待核实原典]` | `unmapped_yet` | `ReserveCoupledReading` (`(2,3,M)` 风车瓶颈); `GenerativeViability` (`floor + V_O + ifaceDraw ≤ res`) | 多纹状体–前额叶门控环路（输入门/输出门/遗忘门）的有限槽位容量；认知控制收益与代谢/主观疲劳成本（EVC）的实时动态权衡 | 若工作记忆容量受限于连续干扰/相位复用而非离散槽位鸽巢壁垒，则 `FiniteCounting` 槽位模型需升级为连续干扰模型 |
| **NS-06** 海马体–新皮层互补学习系统（CLS）与睡眠巩固 | McClelland et al. 1995 (CLS); Kumaran et al. 2016; Wilson & McNaughton 1994 (Replay) `[待核实原典]` | `unmapped_yet` | `PlanTransferAndOptions`（离线模拟与向下编译）; `UpdatesKeepFree` | 快学稀疏情节编码（海马体，防特征混叠）与慢速分布式结构提取（新皮层，防灾难性遗忘）的互补耦合；清醒/睡眠尖波涟漪（SWR）重放与反事实重构 | 若单系统在无海马体快慢分离下通过交错训练也能达到同样保留率，或睡眠重放被证明主要是突触稳态下调（SHY 假说）而非信息编译 |
| **NS-07** 脑岛–前扣带回内感受、异态调节与异态负荷 | Sterling 2012 (Allostasis); McEwen 1998 (Allostatic Load); Barrett & Simmons 2015 (EPIC); Craig 2009 `[待核实原典]` | `unmapped_yet` | [`SOCIETAL-ALLOSTASIS.md`](../../theories/becoming/topics/SOCIETAL-ALLOSTASIS.md); `ReserveCoupledReading`（内感受紧迫度） | 预期性生理调节（异态调节）作为降低未来生存赤字的闭合反馈；长期慢性应激如何通过 HPA 轴/炎症正反馈积累不可逆**异态负荷**并拖垮整体可行域 | 区分“前瞻性设定点重设”与单纯“慢反馈迟滞”：若可测量生理指标并未先于赤字发生预期性偏移，则异态调节假说不成立 |
| **NS-08** 神经调质作为全局元参数路由（DA / NE / ACh / 5-HT） | Yu & Dayan 2005 (ACh/NE); Doya 2002 (DA/5-HT/NE/ACh 元参数假说); Aston-Jones & Cohen 2005 (LC-NE) `[待核实原典]` | `unmapped_yet` | `AffectiveAttractors`（仅行为相图，无生理递质）; `OperationalSpace` | 形式评估“四递质分别路由奖励预测/意外探索-增益/自下而上感官精度/时间折扣 $\delta$”这一多轴非线性控制系统；严禁将其当作已定论的 1 对 1 字典 | Doya 2002 本身是高度简化的工作假说（如 5-HT 同时参与惩罚/耐心/抑制多角色，DA 同时管动机 vigor 与 RPE）；任何单递质-单参数硬对应均应受实验反例否决 |
| **NS-09** 杏仁核–vmPFC 情绪消退、重激活与创伤迟滞 | LeDoux 2000; Quirk & Mueller 2008 (Extinction); Bouton 2004 (Renewal/Reinstatement) `[待核实原典]` | `unmapped_yet` | `AffectiveAttractors`（双稳态信任/创伤迟滞，Lab A3a 双边修复）；`ClosedCapture` | 消退学习不是“抹掉杏仁核旧连接”，而是通过 vmPFC 生长出**新的语境依赖抑制性覆盖回路**；因此旧吸引子在语境切换（Renewal）或压力下随时恢复（Spontaneous Recovery） | 结合 `psych` cross-walk 审视：真实消退对新旧记忆的语境依赖比现有单一标量双稳态模型更丰富（需引入语境切换门控） |
| **NS-10** 全局工作空间（GNW）、高阶理论（HOT）与意识科学边界 | Dehaene & Changeux 2011 (GNW); Lau & Rosenthal 2011 (HOT); Tononi (IIT) `[待核实原典]` | `unmapped_yet` | `SeeingTheWay`（`«共见»` vs `«重测»`）; `ScaleIrreducibility`; [03-KNOWING.md#open](../../theories/becoming/chapters/03-KNOWING.md#open) | 仅做**功能性结构对照**：广播点燃（ignition）与 `Obs` 全局路由、高阶表征与元认知指针、`IIT` 不可约简信息与 `ScaleIrreducibility` 的形式同异；**严格不把功能可分辨性等同于主观体验（qualia）** | 若某无全局广播点燃的局部回路实现了等价跨模态协调，或无整合信息提升的系统展现同等行为鲁棒性；并严守 Firewall 1 & 2 |

---

## 三、Rule 4 压缩诊断：可复用的现有内核 vs. 真正需新增的 4 个底层原语

按照 [`AGENTS.md`](../../AGENTS.md) **Rule 4（一事一说、相接且压缩）**，**绝不能**为深度学习或神经科学每写一篇论文就另造一套平行的 `Toy*.lean` 包。盘点下来，大量表层现象可以直接实例化现有内核，**真正需要新增的跨学科数学原语只有 4 个**。

### 3.1 可直接复用 / 实例化现有内核的部分（不新造轮子）

1. **皮层 E/I 平衡与神经元过激发逃逸** $\longrightarrow$ 直接实例化 [`WillemsDissipative.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/WillemsDissipative.lean)（`n`-节点 M-矩阵小增益定理与超阈指数逃逸）。
2. **RLHF / DPO 中的 KL 正则与温度 $\theta$ 相变** $\longrightarrow$ 直接实例化 [`ProbabilityCore/DonskerVaradhan.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/probability-core/ProbabilityCore/DonskerVaradhan.lean)（变分对偶、$\theta \to 0^+$ 期望与 $\theta \to +\infty$ 最坏情况极小极大连续插值）。
3. **基底节 STN 暂停与习惯刚性** $\longrightarrow$ 直接对接 [`ChoiceCountCapture.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ChoiceCountCapture.lean) 与 [`HoldBeforeSteeringTheory.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/HoldBeforeSteeringTheory.lean)。
4. **睡眠/离线推演向快通道习惯编译** $\longrightarrow$ 直接对接 [`PlanTransferAndOptions.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/PlanTransferAndOptions.lean)（保留抗硬化绊线）。
5. **残差网络前向信号保真** $\longrightarrow$ 直接复用 [`FrobeniusResidual.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/real-dynamics/RealDynamics/FrobeniusResidual.lean) 与 [`ContinualWeightFlowBridge.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/ContinualWeightFlowBridge.lean)。

### 3.2 真正缺失的 4 个跨学科底层数学原语（兼打通深度学习与神经科学）

1. **原语 1：双时间尺度稳态可塑性（Dual-Timescale Plasticity & Homeostasis）**
   - **它同时打通什么**：① 神经科学中的 `STDP（快正反馈）+ 稳态突触缩放（慢负反馈）`；② 海马体（快情景编码）+ 新皮层（慢分布提取）CLS 巩固；③ 深度学习中的 `In-Context 快态激活更新（KV/Attention）+ 慢权重 SGD/Adam 更新`。
   - **核心待证形式定理**：给出快慢耦合双时间尺度系统在何种时间尺度分离比 $\varepsilon = \tau_{\text{fast}} / \tau_{\text{slow}}$ 与稳态回拉增益下，既维持快态对新境的响应性（不陷入 `λ = 1` 僵化），又不诱发慢权重灾难性遗忘或激发态正反馈逃逸（入核进入 `Becoming.Viability.Kernel`）。
2. **原语 2：非正交特征叠加与跨任务干涉几何（Superposition & Cross-Task Interference）**
   - **它同时打通什么**：① Transformer 残差流中的特征叠加（$M$ 个特征压入 $d \ll M$ 维空间）；② 深度学习灾难性遗忘；③ `TESTS.md` 早就暴露但尚未理论闭合的 **`EM1` 函数逼近泄漏墙**（以及 `UpdatesKeepFree` 的非正交推广）。
   - **核心待证形式定理**：给定特征字典准正交界（Welch bound / 相干性 $\mu_{\text{coh}}$）与激活稀疏度 $k$，建立「压缩容量增益 vs. 跨任务梯度干涉 / 盲区混叠下界」的定量折中定理——准确刻画何时表征叠加仍可被线性/稀疏探针解码，何时必然发生跨纤维误判（对接 `Modal.agree_refutes_closed_cert`）。
3. **原语 3：连续精度加权分层推断与非平衡误差传递（Hierarchical Precision-Weighted Inference）**
   - **它同时打通什么**：① 正面关闭 [`FREE-ENERGY-PRINCIPLE.md`](../../theories/becoming/topics/FREE-ENERGY-PRINCIPLE.md) §5 的缺口（连续时间/状态、精度动力学、分层预测编码）；② 深度学习中带门控/温度调制的注意力与层间残差误差传递。
   - **核心待证形式定理**：在分层连续动力系统上形式化动态精度权重 $\Pi_\ell(t)$ 与误差更新，证明**精度两墙相变**——精度更新过激或无下限锚定产生“自封幻觉锁”（对应内生判断劫持），精度衰减或深度漏斗超限则使底层异常无法穿透至高层策略（对接 `PassThrough` 深度退化墙）。
4. **原语 4：边缘稳定（Edge-of-Stability）与带状态自适应优化追踪（Adaptive & Non-Convex Tracking）**
   - **它同时打通什么**：将 [`NonStationarySGDTrackingTheory.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/NonStationarySGDTrackingTheory.lean) 从「星型 $\mu$-$L$ 余强制 + 严格 $\eta < 2/L$」推广到真实深度训练常见区域——包含带二阶动量/自适应缩放状态 $(m_t, v_t)$ 的追踪管，以及在半局部/非凸边缘处有界震荡而不指数爆炸的条件，并反过来检验该自适应状态自身的滞后对 `PacedStock` / `SlowingDown` 时限警报的延迟放大效应。

---

## 四、分阶段推进路线图（Phase 0 → Phase 3，严格 Rule 2 + Rule 7）

> 全程严格遵循本机开发与实证纪律（[`AGENTS.md`](../../AGENTS.md) Rule 7：不外推、不擅自外发、不开付费云算力；先在本地 CPU / 小模型与离线公开数据完成可复现验证）。

| 阶段 | 核心目标与寄存器 | 具体交付物（拟建范围，未动冻结文件） | 退出判据（Exit Gate） |
|---|---|---|---|
| **Phase 0**<br>Crosswalk 建账与原典核验 | **`公 ⇄`（Common Ground）**<br>补齐学科目录，消灭凭记忆转述 | 1. 遵循 `_process/RESULT-WORKFLOW.md` 与 `atlas.py` 规范，为 `CROSSWALK` 筹备 `Deep Learning Mechanisms`（`DL-01..10`）与 `Computational & Systems Neuroscience`（`NS-01..10`）两个新分组草案。<br>2. 逐条核对一次文献（论文原文方程、前提与边界），淘汰 `ai-knowledge` 未核对转述，给出每条的 `agreement / scope / divergence / contrary-reading` 初始判定。 | 全部 `20` 个条目有可核查的原文出处（卷期/章节/定理或实验限制）与明确的 Rule 2 反例，不再出现概念混用或无边界类比。 |
| **Phase 1**<br>统一双时间尺度原语（最高杠杆） | **`理 ⊢`（Formal Theory）**<br>一石三鸟贯通可塑性、ICL 与 CLS | 1. 在 `Extended Domains`（`Mathlib`）新建一个精简 Lean 4 包（例如 `DualTimescalePlasticity`），证明**原语 1**（快慢双时间尺度 + 稳态负反馈入核 `Viability.Kernel`）与**原语 2 的有限维基础版**（非正交字典相干性界下的干涉与盲区混叠分离）。<br>2. 显式给出不满足稳态回拉时的失控逃逸反例，与满足但过度锁定时的僵化反例，并接入 `EvaluativeIndependence`（`独 ⊭`）。 | `lake build` 零 `sorry`/`warning`，独立 Python 校验器用 `Lean.collectAxioms` 核对全部声明只用标准三公理（核心逻辑层尽量保持 `0-ax`），且通过篡改测试。 |
| **Phase 2**<br>深度学习深水区扩展与本地试界场 | **`理 ⊢` + `用 ▷`**<br>从星型凸 MLP 走向小 Transformer | 1. **形式侧**：推进**原语 3（精度分层推断）**与**原语 4（自适应优化追踪管）**，显式对接 `PassThrough` 与 `ProbabilityCore.DonskerVaradhan`。<br>2. **实证侧**：升级 [`prospective-daoli-neural-guard`](../../experiments/prospective-daoli-neural-guard/RESULTS.md)，在本地 CPU 上构建预注册 **Toy Superposition + 小型 Causal Transformer 试界场**，实测：① 叠加态特征混叠如何击穿标准线性监测；② ICL 上下文更新作为快态态势感知（SA）何时会产生“顺从表象但未改慢权重”的表征分裂；③ DPO / RLHF 变分倾斜 $\theta$ 调节两端的过优化 vs. 冻结双墙。 | 事前提交 `FREEZE-SPEC.json`（SHA-256 锁定脚本与协议）再跑盲测种子；接入 `tools/daoli.py audit-trajectory` 与 `check --verify-lean`；诚实保留所有被击穿的假设与失败墙。 |
| **Phase 3**<br>计算神经科学试界场与公开真实数据接触 | **`用 ▷`（Empirical Contact）**<br>跨越纯合成模型，直面真实生物与行为数据 | 1. **合成机制对比（先验可证伪）**：搭建预注册神经机制仿真（STN 冲突暂停 vs. 无暂停冲动、E/I 临界慢化预警、精度失调预测编码模型），对比理论边界。<br>2. **真实公开数据离线接触**（效仿 `TESTS.md` 中 `UE31b` / `MQ6` / `UE32` 的实证精神）：在公开、免费、本地可下载的离线神经/行为标准数据集上做预处理与预注册检验——例如公开脉冲/局部场电位 E/I 临界态与雪崩数据、或公开人类习惯去价值化/强化学习行为数据（直面 de Wit 2018 类反例）。 | **把「能否被真实数据击穿」作为核心价值**：如果某一内核简化假设（如离散计数锁或单一小增益阈值）在真实神经/行为数据上失败，必须像 `UE31b` 一样把失败写入 [`TESTS.md`](../../TESTS.md) 而不是事后改写参数迎合数据。 |

---

## 五、待 Ren 拍板的 3 个起点选择

请决定下一步从哪一环切入（也可组合先后顺序）：

- **选项 A（稳扎建账 · 建议先做或并行）：启动 Phase 0（Crosswalk 双分组 + 原典核验）**
  - 先用 `research` / 文献检索把 `DL-01..10` 与 `NS-01..10` 的原始文献命题、适用条件与反例核实一遍，把 Crosswalk 空白盘清、在 `_process/BECOMING-WORKBOARD.md` 认领正式行。
- **选项 B（理论最高杠杆 · 优先推荐）：启动 Phase 1（「双时间尺度稳态可塑性 + 非正交干涉」Lean 原语）**
  - 只用一个紧凑新包把 **STDP+稳态缩放、海马体+新皮层 CLS、Transformer ICL+慢权重、特征叠加干涉/`EM1` 泄漏** 四条线同时接到现有 `Viability.Kernel` 与 `WillemsDissipative` 上，贯彻 Rule 1（Lean 先行）与 Rule 4（最大压缩）。
- **选项 C（贴近 AI 对齐工程）：直接推进 Phase 2（本地小 Transformer 护轨与叠加态试界场）**
  - 在 `prospective-daoli-neural-guard` 的基础上，直接做本地小 Transformer 的 Superposition 盲区、ICL 伪对齐与 DPO/RLHF $\theta$ 相变试界场，配合 `tools/daoli.py` 验证深度学习内部真实破缺。

> *注：按 [`AGENTS.md`](../../AGENTS.md) Rule 6，在正式动工修改 `CROSSWALK`、新建 Lean 包或新建实验目录前，需先在 [`_process/BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md) 认领对应条目，并继续保持「诚实是底线、见道与构造机制为主线」的基调。*
