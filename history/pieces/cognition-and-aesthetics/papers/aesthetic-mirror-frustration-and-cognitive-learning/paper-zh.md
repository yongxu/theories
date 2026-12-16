# 美之镜像、受挫粘合与认知学习的统一边界

*Track C（仓库内部文档）· Row `HA2` · 构建于收敛分支 `antigravity/ha2-aesthetic-cognition-mirror-20261206`（合入 `main @ 6f56c7bbe6`，严格遵循 Rule 7 仅作本地内部文档，未推送或外发）。形式定理对应包 `AestheticCognitionMirror`（`4` 个 `Init`-only `[]` 零公理 L1 模块 + `2` 个 Std-3 Mathlib L2 模块 + 根导出；已在 `Lean v4.30.0-rc2` 下串行零报错零告警通过 `3699` 作业编译：`177` 条显式定理声明〔`140` 条 `[]` L1 + `37` 条 Std-3 L2〕/ 回执共录 `189` 条定理、`597` 条声明；`10/10` 负向篡改门全过；验签回执 SHA-256：`4f6c406e3817f6af0a8237df01c65a174555bf73d67f7b38b2bab52726af763f`）；实证检验对应五座相互独立的预注册压力实验室 `experiments/aesthetic-cognition-mirror-lab/t1..t5`（各自 `N = 80`/臂，`-B -O` 下共 `99/99` 单元测试通过，全部分布外准则命中，且如实保留五堵边界墙 `WALL-T1`–`WALL-T5`；已根据 Codex `gpt-6.2-astra/high` 对抗审校收紧全部表述，见 [`ADVERSARIAL-REVIEW-NOTES.md`](ADVERSARIAL-REVIEW-NOTES.md)）。*

---

## 摘要

前作 `HA1`（`HarmonyAesthetics`，Paper 20）在正面上安顿了 **`真 · 谐 · 和 · 好 · 美 · 善`** 六字边界、音差粘合障碍、`乱 / 和 / 同` 三分以及留白 `空/止`。然而，正侧地图天然指向五个紧迫的镜像问题：(1) 为什么活系统会演化出 **“腻、不协和、断裂、侘寂”** 这些看似负面的审美反应？它们分别在怎样的余量与留白条件下起建设性作用，越过哪条边界会击穿安全底线？(2) 当创作者、批评家与受众共同选型时，零代价模仿如何在保住自身储备的同时把正典锁死为 **媚俗（`KitschTong`）**，又为何群体共识单靠表面读数无法分辨真创新与 **泡沫炒作**？(3) 十二五度音差究竟是音乐里的孤立特例，还是 **任意长度闭环** 全纯受挫（`Holonomy`）与受挫面混合标量升高的 `L = 12` 切片？(4) 真实选择器看不见全六坐标，而是被 **粗粒度观测合并**、被 **固定代理诱导（Goodhart）**、且面对 **滞后损耗**；参数化的动态六字门控如何在有限滞后下守住安全地板与汇合，它的极限又在哪里？(5) 审美机制与神经/认知学习动力学究竟能否在形式定理中共用共同不变量，并在微型神经网络实验中看到对应现象？

在 **同一条因果流** 与 **二维骨架（`理 ⊢ · 用 ▷ · 向〔生〕 ∅_dyn` × `验 ⊭ · 独 ⊭`，贯以公 `⇄`）** 下，`HA2` 五路纵深工作给出机械可核（Lean 4）与可证伪实证（5 座预注册实验室）兼具的地图：

1. **负向审美、余量阈值与留白边界（`T1`, `NegativeAestheticsAndRupture`）**：储备余量 **`res - floor`** 控制了三道边界——腻味推力打破常数初始母题（`fun _ => a.motif`）停滞与越界崩溃的三明治界（`satiation_repulsion_escapes_tong_vs_luan`）、受助不协和跃出局域浅盆地的恰当充要门槛 `floor + barrierDepth ≤ res`（低于该值时探索步被门控拒绝而非直接坠毁，`monotone_consonance_trapped_vs_dissonant_excursion`），以及正安全地板与“一次破底即永不复原”前提下的首击创伤线（`excursion_exceeding_headroom_causes_irreversible_trauma`）；而在 `wabi_sabi_asymmetry_preserves_slack_and_open_future` 中，带有正余量 `slack` 的侘寂工艺先由 `slack` 吸收扰动与观察者共创输入、仅当消耗超过 `slack + (res - floor)` 时才触及地板。
2. **品味共同体、脱离媚俗代价与泡沫盲区（`T2`, `TasteCommunityAndStyleEvolution`）**：显式构造四相文化周期见证 `cultural_four_regime_cycle_inhabited`，证明零代价模仿必压扁多样性并停滞在可行 `IsExhaustedTong`（`cheap_imitation_lands_in_kitsch`、`popularity_imitation_collapses_canon_to_kitsch`）；从 `KitschInflation` 逃逸的唯一合法通道是支付 `1 ≤ cost ≤ headroom` 的对角跃迁（`kitsch_exits_only_by_costly_diagonal_lift`），而持续执行对角错位步进的多元正典即便在 `craftCost = 0` 下也可留在 `Viability.Kernel`（`costly_signal_and_diagonal_lift_preserves_plural_canon`）；借助 `Kernel.Modal.merged_reads_alike`，群体表面共识无法区分真创新与协调泡沫，直到以读取**真实端口敞开与实付代价**的探针宽化观测（`consensus_score_alike`、`popularity_consensus_blind_to_hype_bubble`、`grounded_probe_separates_hype_bubble`）。
3. **任意环长受挫全纯、总受挫峰值与帕累托支配（`T3`, `FrustrationGluingCore` & `FrustrationPhaseBridge`）**：在 `Init`-only L1 证明任意非空循环存在匹配顶势的充要条件是布尔异或全纯为 `false`（`zero_holonomy_iff_potential_witness`），奇全纯排除等长精确实现并给出同长失配计数 `hammingDistance = 1` 的积分见证（`odd_holonomy_cycle_frustration_exactly_one_edge`、`frustrated_triangle_no_zero_discrepancy`）以及 `Becoming.LinearSystem.Contradicts` 与 `≤ L - 1` 边上界（`general_odd_cycle_gluing_contradiction`），并将 `HA1` 的十二五度矛盾并列接入（`comma_cycle_as_concentrated_defect_case`、`pythagorean_twelve_cycle_frustrated`）。在 L2 对任意 `L ≥ 2` 与实全纯 `h ≠ 0` 证明 `|h|/L` 极小极大下界与狼五度 `L×` 集中二分并从中直接推导 `HA1` 的十二律定理（`general_cycle_holonomy_minimax_and_wolf_dichotomy`、`pythagorean_twelve_cycle_as_holonomy_case`）；同时严格区分两点：在第三声部被钉住的三元受挫面上，两个最优妥协 `(1, -1)` 与 `(-1, 1)` 之间的一切严格凸混合均推高**总受挫标量**（中点 `3/2`，`frustrated_pareto_interpolation_dead_zone`），且在分键误差上中点 `(1/2, 1/2, 1/2)` 被另一点 **`(0, 1)`** 严格帕累托支配（`interpolation_midpoint_pareto_dominated`，而非被端点分键支配），而受挫力学对均摊或集中选型保持 **`独 ⊭`** 中立（`frustration_mechanics_never_entails_value_selection`）。
4. **粗观测、Goodhart 与参数化滞后下的动态六字门控（`T4`, `DynamicSixWordMechanism`）**：刻画粗观测合并必然诱捕汇合评分器且观测可分恰等价于存在偏好某一方的因子评分（`coarse_obs_score_admits_counterfeit_capture`、`coarse_obs_separates_iff_some_score_prefers`、`coarse_surface_score_captured_by_every_counterfeit`）；构造微扰在摧毁 `真` 与 `善` 时绝不降低静态代理分且具正等级权重时严格升高（`static_partial_proxy_defeated_by_goodhart_hidden_drain`、`static_proxy_saturates_without_graded_weight`）；将五门控与 `Becoming.PacedStock` 复合得到含汇合起点与正滞后下的充要不变核（`dynamic_six_gate_preserves_confluence_under_bounded_lag`、`dynamic_six_gate_viable_iff_headroom_margin`）。在给定滞后参数 `latency = N + N - 1` 时，哪怕零假面渗入，余量不足仍必在 `2N - 1` 步破底（`stealth_burst_exceeds_headroom_beats_dynamic_six_gate`），与 `Becoming.Pace` 区分 `N`-态课程所需 `2N - 1` 步下界（`stealth_detection_window_lower_bound`）及双不可推（`dynamic_six_gate_boundary_separations`）并列。
5. **审美与认知学习的共构定理桥（`T5`, `AestheticCognitiveLearningBridge`）**：在一组定理内共同引入 `HarmonyAesthetics`、`NeuralCognitiveDynamics` 与 `Becoming`（对独立载体参量联合陈述，而非推出载体同构）：(i) `memoryless_loss_confuses_flat_start_and_compression_progress` 与 `final_loss_certifier_misses_acquisition` 将 3 步终态损失列表（均长 3 步，压缩进步 `0` vs `8`）与 `HA1` 的终态和弦商（音乐轨迹长度/深度 `1` vs `3`）并列置于 `Kernel.Modal.merged_reads_alike` 下；(ii) `plasticity_gain_sharp_sandwich`（含发散需初差 `e₀ ≠ 0`）与 `plasticity_slack_sandwich_vs_collapse_and_forgetting` 将 `HA1` 留白与 `DualTimescalePlasticity` 跟踪管（依上游正干扰界与存在逃逸历史而非全历史发散）并联成冻结 `同` / 管内 `和` / 逃逸 `乱` 对比；(iii) `synthetic_prefix_monitor_passes_closed_echo` 与 `closed_synthetic_recursion_drifts_into_huan_illusion` 将仅读内部精确损失前缀的审查盲区与 `HA1` 封闭幻境 `幻`、先验锁死并联；(iv) `rhythmic_interleaved_consolidation_beats_single_shot_update` 将 `HA1` 双 `1/10` 脉冲跨 `1/3` 阈值定理与 `|1 - 1/10| < 1` 收缩并联，而 `learning_persistence_leaves_value_open` 守住 **`独 ⊭`**；并在真实 `1 -> H -> 1` `tanh` MLP 实验中对照检验其经验表现。

---

## 1. 引言：正图之外的镜像与边界校准动机

`HA1` 从正面勾勒了秩序与价值边界，但在真实演化与对抗环境中，理解边界从两处失稳处展开：一方面是**负向与多智能体审美机制**（腻味排斥、暂入不协和、受挫循环全纯、代价阈值、共谋泡沫）；另一方面是**不透明评估器与学习动力学**（粗粒度观测商盲、静态代理 Goodhart、带延迟损耗门控、合成自举退化与有限上限跨阈巩固）。

`HA2` 在 `AestheticCognitionMirror` 包中把这些轴线各自做到精确反例与紧边界：4 个 `[]` L1 模块与 2 个 Std-3 L2 模块共 `177` 条显式定理声明 / `189` 条回执分类定理（其中 `DynamicSixWordMechanism` 含 `12` 条结构体字段自动投影定理），经 Codex `gpt-6.2-astra/high` 只读审校后，我们把每条形式陈述与 5 座实验室指标严格对齐到真实代码前提与实际分母，拒绝任何越界修辞。

---

## 2. 轨道 T1：负向审美、余量阈值与留白边界

### 2.1 Lean 模块：`NegativeAestheticsAndRupture`（L1, `Init`-only）

- **腻味推动三明治（`satiation_repulsion_escapes_tong_vs_luan`）**：以推力 `rep` 推动重复母题转向。`rep = 0` 时停留在对初始常值预测器 `fun _ => a.motif` 的 `IsExhaustedTong`（多样性 `1`）；`0 < rep ≤ res - floor` 时保持可行且打破该常值预测器、多样性持续 `≥ 2`（但并非排除了预知推进规律的确定性预测器）；`rep > res - floor` 时首步跌破地板进入 `乱`。
- **不协和跨盆通道（`monotone_consonance_trapped_vs_dissonant_excursion`）**：`landscapeConsonance : Nat → Nat` 在浅峰 `1` 取 `2`、谷底 `2` 及 `> 4` 位置取 `0`、平台 `{3, 4}` 取 `3`（在 `{3, 4}` 上 `monoProcess` 满足 `OpenFuture`）。单调搜寻在 `{0, 1}` 形成自有 `Viability.Kernel`；而按储备支付降幅的 `excursionProcess` 当且仅当 `floor + barrierDepth ≤ res` 时穿过谷底抵达平台站点 `3`（若不足，探索步被拒绝留在浅盆，不会因此跌破地板）。
- **正地板首击创伤线与侘寂留白（`excursion_exceeding_headroom_causes_irreversible_trauma`、`wabi_sabi_asymmetry_preserves_slack_and_open_future`）**：在显式建模前提 **`0 < floor` 且跌破地板后永不回升** 下，首步冲击拟合 `res - floor` 则永久保底，首次超越 `res - floor` 即永久低于地板。借助 `NegativeSpaceFrame`，可行的 `IsWabiSabi` 先以 `slack` 缓冲微扰并承接共创（只有净耗超过 **`slack + (res - floor)`** 时才击穿地板），与 `IsDeadPerfection`、`IsChaoticBreakdown` 互斥（注：零缺陷零余量且已低于地板的构型可同时落入后两者定义）。

### 2.2 实证与失效墙：`t1_negative_aesthetics` 与 `WALL-T1`

在保留种子 `75101..75180`（`N = 80`/臂）上，`H1`（$p = 1.09 \times 10^{-47}$）、`H2`（资助跨越 `0.850` vs 单调 `0.000`, $p = 3.94 \times 10^{-33}$）、`H3` 与 `H4`（`1.000` vs `0.000`, $p = 1.09 \times 10^{-47}$）悉数通过。**`WALL-T1`**（`0.588` 破底 at $\sigma = 3.0$ vs `0.000` at $\sigma = 0.3$, $p = 3.90 \times 10^{-19}$）使用承诺后的**正半轴截断取整高斯冲击**（`sim.py:315`，因此增大 $\sigma$ 既提高方差也抬高平均额外消耗）——证明计划均值在余量内不能担保带后续随机冲击的实际轨迹安全。

---

## 3. 轨道 T2：品味共同体、脱离媚俗代价与泡沫盲区

### 3.1 Lean 模块：`TasteCommunityAndStyleEvolution`（L1, `Init`-only）

- **四相周期与流行模仿坍缩**：`cultural_four_regime_cycle_inhabited` 构造 `AvantGarde → Canon → KitschInflation → DiagonalBreakthrough → Canon` 追踪链。`cheap_imitation_lands_in_kitsch` 与 `popularity_imitation_collapses_canon_to_kitsch` 证明零成本全员抄袭流行冠军模板会在首步压扁多样性至 `≤ 1` 并触发 `IsExhaustedTong`，同时储备全程不低于初始值。
- **脱离媚俗与持续多元之精确区别**：`kitsch_exits_only_by_costly_diagonal_lift` 证明**处于 `KitschInflation` 状态时**的迁移规则要求正代价跃迁（`1 ≤ cost ≤ headroom`）；而在多元正典内若策略主动沿共同体预测持续执行对角错位（`[pred + 1, pred]`），即便在 `craftCost = headroom = 0` 下也能靠 `costly_signal_and_diagonal_lift_preserves_plural_canon` 留在 `Viability.Kernel` 中。
- **共识盲区与实端口探针**：`consensus_score_alike` 与 `popularity_consensus_blind_to_hype_bubble` 实例化 `Kernel.Modal.merged_reads_alike`：表面投票、背书与表面多样性均重合的真创新与泡沫无法被表面评分或表面闭合证书区分；只有直接读取**真实端口位与实付代价**的 `grounded_probe_separates_hype_bubble` 才能精确分离。

### 3.2 实证与失效墙：`t2_taste_community` 与 `WALL-T2`

在种子 `75201..75280`（`N = 80`/臂）上 `H-T2-1`–`H-T2-4` 悉数通过（均 $p = 1.09 \times 10^{-47}$）。**`WALL-T2`** 揭示两点关键实验限制：(1) 设潜移幅度 `[0.03, 0.06]` 的协同水军以 `0.550` 通过 `k = 12` 方差监测（`p = 1.38e-17`），在 `k = 400` 降至 `0.000`——具体窗长可被小信号绕过体现 `验 ⊭`；(2) 与读取真实 `portOpen` 的 Lean 探针不同，实验室的 `WALL-T2` 模拟了**可购买代价且同时伪造 `port_reported_open = True` 的自报探针**，从而在实验手臂中 `1.000` 绕过探针——警示若端口不可独立核实而退化为自报，则付出可买通代价的泡沫仍能过关。

---

## 4. 轨道 T3：任意环长受挫粘合、总受挫峰值与帕累托支配

### 4.1 Lean 模块：`FrustrationGluingCore`（L1）与 `FrustrationPhaseBridge`（L2）

- **全纯离散定理与同长边界**：`zero_holonomy_iff_potential_witness` 对**任意长度**非空边缺陷给出成势充要条件 `holonomy = false`。当全纯为 `true` 时，`odd_holonomy_cycle_frustration_exactly_one_edge` 排除等长精确实现 `cycleCoboundary start rest = d :: ds` 并构造同长下 `hammingDistance = 1` 的见证（注意 `hammingDistance` 在设计上对齐输入等长边表、忽略多余尾长；严格按长度 `L` 证明至少 1 条失配与 `≤ L - 1` 匹配上界的由 `general_odd_cycle_gluing_contradiction` 的 `Contradicts` 给出），`comma_cycle_as_concentrated_defect_case` 将该矛盾与 `HA1` 的 `Fin` 索引音差矛盾并列收入。
- **极小极大、`HA1` 推导、总受挫峰值与 `(0, 1)` 帕累托支配**：在 L2，`general_cycle_holonomy_minimax_and_wolf_dichotomy` 对一切 `L ≥ 2`, `h ≠ 0` 证明 `|h|/L` 极小极大界与 `L×` 狼五度集中，而 `pythagorean_twelve_cycle_as_holonomy_case` 直接从其推导出 `HA1` 的十二律定理。针对三元松弛面 `1 + (1 - p₁)(1 - p₂)/2`（钉住第三声部 `-1`）：必须精准陈述为**总受挫标量死区＋另点帕累托支配**——`frustrated_pareto_interpolation_dead_zone` 证明两个端点 `(1, -1)` 与 `(-1, 1)` 都把**总受挫标量**压到地板 `1` 而一切严格凸混合的**总受挫标量**严格更大（中点 `3/2`，而非端点本身在分键误差 `(0,1,0)` / `(0,0,1)` 上支配中点 `(½,½,½)`）；恰恰由 **`interpolation_midpoint_pareto_dominated`** 证明 **`(0, 1)` 在三条键误差上全部不劣于且严格优于中点 `(0, 0)`**，同时 `compromise_endpoints_pareto_optimal` 证明两端点在 `[-1, 1]²` 内均帕累托最优；而 `frustration_mechanics_never_entails_value_selection` 保持 **`独 ⊭`**。

### 4.2 实证与失效墙：`t3_frustration_gluing` 与 `WALL-T3`

`t3_frustration_gluing`（`75301..75380`）**4/4** 准则命中：6 组环长无地板违例（随机混合相对极小极大比随 $L$ 至 `45.86`）；`240/240` 随机立方图全纯一致；`47` 个远距立方配对出现混合峰值；`65` 自旋块环整块移达成 `80/80` vs 单步贪心 `1/80`（McNemar `p = 3.31e-24`）。**重要平衡揭示（`WALL-T3`）**：插值死区并非全图普遍成立——在 `6160/6160` 对**相邻**环基态（差异边集内部无边）上插值完全平坦（随机立方图中落入平坦子类目配对数为 `0`，无合格平坦配对）；`cluster_bounded_J1` 单块簇移动仍失败 `44/80`；随机无块 3-正则图上双边簇翻转对 `35/80` 贪心受困实例**救回 `0/35`**。

---

## 5. 轨道 T4：粗观测、Goodhart 与参数化滞后下的动态六字门控

### 5.1 Lean 模块：`DynamicSixWordMechanism`（L1, `Init`-only）

- **盲化与可分刻画**：`coarse_obs_score_admits_counterfeit_capture` 证明若 `obs` 把真实汇合态与任一五假面合并，则一切分解评分器无法偏好汇合；`coarse_obs_separates_iff_some_score_prefers` 证明 `obs s ≠ obs t` 存在某个能分清它们的因子评分（并不意味着任意固定选择器自动防俘获）。`coarse_surface_score_captured_by_every_counterfeit` 给出同时向五种假面投降的具体观测商。
- **Goodhart 击穿与滞后参数化闭环**：`static_partial_proxy_defeated_by_goodhart_hidden_drain` 证明显式微扰毁掉 `真`、`善` 与汇合同时保持线性代理不降（存在正等级权重时严格上升，`static_proxy_saturates_without_graded_weight`）。将 `sixGatesPass` 与 `Becoming.PacedStock` 复合得到汇合起点、正地板与正滞后下的充要核（`dynamic_six_gate_preserves_confluence_under_bounded_lag`、`dynamic_six_gate_viable_iff_headroom_margin`）。在 `stealth_burst_exceeds_headroom_beats_dynamic_six_gate` 中，**作为前提输入** `latency = N + N - 1`（`hWindow`，并非直接从门控本身推导出），并在余量短缺时于第 `2N - 1` 步在零假面渗入下破底；`stealth_detection_window_lower_bound` 则引入 `Becoming.Pace` 的 `2N - 1` 状态区分下界解释何以短窗口不足，配合双不可推 `dynamic_six_gate_boundary_separations`。

### 5.2 实证与失效墙：`t4_dynamic_six_word` 与 `WALL-T4`

白盒实验室（`75401..75480`）**10/10** 准则通过：静态标量 `80/80` 首步被俘；线性代理在全部 79 个含等级权重种子首步被俘；动态六门控达成 `0/80` 被俘、`0/1231` 攻击通过、`1151/1151` 诚实提议通过，并在动态门控臂的 `57,168` 候选审计中零误受零误拒（注：四个静态选择器手臂不触发候选级审计，其候选误受/误拒计为 `0` 仅反映未审计分母为 `0`）。消融实验去掉端口/异质/见证分别引发 `80/80` 假面俘获，去掉席位门控测得 `80/80` **结构完好但价值席位未满足**（`sound mechanics with unmet seat`）。穷举 $N = 1..6$ 全部精确命中 `2N - 1` 窗下界；**`WALL-T4`** 在 `delta = -1` 精确 `80/80` 于第 `2N - 1` 步在 `0/80` 俘获下破底。

---

## 6. 轨道 T5：审美与认知学习的共构定理桥及微型 MLP 实验

### 6.1 Lean 模块：`AestheticCognitiveLearningBridge`（L2, `AestheticCognitionMirrorDynamics`）

必须如实界定 `T5` 的形式范围：各定理并非从一个领域的公理推出另一领域的动力学，而是**在共享定理中将独立载体参数上的 `HarmonyAesthetics` 与 `NeuralCognitiveDynamics` 结果直接联立**（`aesthetic_cognitive_master_synthesis` 归总这四组联合定理）：
1. **终态损失与终态和弦同构商盲（`memoryless_loss_confuses_flat_start_and_compression_progress`、`final_loss_certifier_misses_acquisition`）**：通过 `Kernel.Modal.merged_reads_alike` 分别对两套长度 `3` 的损失序列（压缩进步 `0` vs `8`）与 `HA1` 和弦序列（音乐轨迹深度 `1` vs `3`）成立，说明仅看终态值的判据同样盲化。
2. **标量收敛三明治与快慢可塑性管（`plasticity_gain_sharp_sandwich`、`plasticity_slack_sandwich_vs_collapse_and_forgetting`）**：在 `e₀ ≠ 0` 下证明一维增益 `g > 2` 无界发散、在 `0 < g < 2` 收缩，并与 `HA1` 留白及 `DualTimescalePlasticity`（含 `v_f, v_s` 与非负干扰界 `Rw ≥ 0` 下的永远核 vs “不存在全局可存核即存在逃逸历史”）并列陈述。
3. **封闭递归与封闭幻境 `幻`（`synthetic_prefix_monitor_passes_closed_echo`、`closed_synthetic_recursion_drifts_into_huan_illusion`）**：凡**仅以精确内部损失前缀为条件且健全**的审查器必定放行闭环回声迹（`FinitePrefixFirewall.sound_prefix_monitor_passes_bad`），并列 `HA1` 的 `幻` 与过自信先验锁死壁垒。
4. **双脉冲越坎与单步限幅收缩（`rhythmic_interleaved_consolidation_beats_single_shot_update`、`learning_persistence_leaves_value_open`）**：在联合定理内同时实例化 `HA1` 双 `1/10` 脉冲跨 `1/3` 复制阈值与 `|1 - 1/10| < 1` 收缩（作为共享抽象动力学机理，具体混合回放策略留在下节实证检验），并以 **`独 ⊭`** 锁定任何压缩或可塑性均不蕴含规范价值。

### 6.2 微型 `1 -> H -> 1` `tanh` MLP 实验室：`t5_cognitive_learning` 与 `WALL-T5`

在 `75501..75580`（`N = 80`/臂；`H-T5-1/2/4` 用 `H = 8` 隐藏单元，`H-T5-3` 与 `WALL-T5` 用 `H = 6`；`-B -O` 下 13 单元测试全过）：
- **`H-T5-1`（支持）**：终态 MSE 判别平台与习得 `AUC_sym = 0.550`（随机水平），压缩进度 `AUC = 0.9995`（中位比 `10.1`）。
- **`H-T5-2`（支持）**：冻结慢权重新任务 `B` 零下降（`0.437`）；高学习率 `1.5` 全发散（`80/80`）。按预注册目标对比（校准锚 vs 冻结与过大 lr），校准锚在真实漂移上以 **`56/68` (`82.4%`)** 居最优，全部 80 种子 **`62/80` (`77.5%`)**；若把未锚定基线一并计入最优 A+B 竞争，则分别为 **`42/68` (`61.8%`)** 与 **`48/80` (`60.0%`)**（保留 A 胜过未锚定臂 `82.5%`）。
- **`H-T5-3`（支持，8 代）**：经 `8` 代闭环合成自训练后，真实测试误差中位数膨胀 **`×3.56`**（98.75% 种子劣于开放端），而内部训练损失仅微降 **`×0.96`**（`0.121` vs 开放 `0.146`，后者还触发 `4/80` 阈值警报，内部损失反向可分 `AUC_sym = 0.782`——显示内部均值“反向更好”，而非永不区分或无界发散的证明）。
- **`H-T5-4`（支持）**：步幅严格限幅 `0.1` 下，**`replay`（混批混合 A 与 B，既有顺序又有数据混入）** 达到 `67/80`（`83.75%`），而仅看 B 的 `blocked` 仅为 `2/80`（`2.5%`, 中位遗忘 A `1.40`）——两者同时改变了数据混合，因此仅靠该实验本身尚不足以把“交错节律”单独剥离于“数据混合”；`single_uncapped` 仅执行单一无上限步即得 `0/80` 联合达标（`100%` 超出步限，其中 `3/80` 种子触及实验室发散哨兵，不等于全域轨迹发散）。
- **`WALL-T5`（`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`）**：注意此处检验的是 21 点网格上的**更新前均方误差（MSE `0.25` 门限，而非 Lean 管的加权绝对能量）**：前 5 阶段稳过 MSE 管后（`79/80 = 98.75%` 清洁前缀），在 `+0.8` 跳变到来时 **`80/80` 全数越出 `0.25` 门限（中位 MSE `0.77–0.80`，其中 `79/80` 紧跟在清洁前缀之后发生）**，在线监测当场驳回。

---

## 7. 总结边界表与交叉引用锚点

| 轨道 | Lean 核心模块（层级） | 核心形式成果（均按实际声明界定） | 如实保留的失效壁 / 局限 |
| :--- | :--- | :--- | :--- |
| **`T1` 负向审美** | `NegativeAestheticsAndRupture`（L1 `[]`） | `satiation_repulsion_escapes_tong_vs_luan`, `monotone_consonance_trapped_vs_dissonant_excursion`, `excursion_exceeding_headroom_causes_irreversible_trauma`, `wabi_sabi_asymmetry_preserves_slack_and_open_future` | 腻味仅破常数预测器 `fun _ => a.motif`；可行侘寂破界门限为 `slack + headroom`；`WALL-T1` 经整定取整高斯冲击（$\sigma = 3.0$）导致 `0.588` 破底 |
| **`T2` 品味共同体** | `TasteCommunityAndStyleEvolution`（L1 `[]`） | `cultural_four_regime_cycle_inhabited`, `cheap_imitation_lands_in_kitsch`, `kitsch_exits_only_by_costly_diagonal_lift`, `popularity_imitation_collapses_canon_to_kitsch`, `costly_signal_and_diagonal_lift_preserves_plural_canon`, `consensus_score_alike`, `popularity_consensus_blind_to_hype_bubble`, `grounded_probe_separates_hype_bubble` | 仅脱离 `KitschInflation` 需正代价，对角步进保持多元在 `craftCost = 0` 下仍可成立；`WALL-T2` 协同偏移 `[0.03,0.06]` 过 `k=12` 窗（`0.550`, `k=400` 为 `0.000`）且通过自报敞口+购买成本探针（`1.000`） |
| **`T3` 受挫粘合** | `FrustrationGluingCore`（L1 `[]`） & `FrustrationPhaseBridge`（L2 Std-3） | `zero_holonomy_iff_potential_witness`, `odd_holonomy_cycle_frustration_exactly_one_edge`, `frustrated_triangle_no_zero_discrepancy`, `general_odd_cycle_gluing_contradiction`, `comma_cycle_as_concentrated_defect_case`, `pythagorean_twelve_cycle_frustrated`, `general_cycle_holonomy_minimax_and_wolf_dichotomy`, `pythagorean_twelve_cycle_as_holonomy_case`, `frustrated_pareto_interpolation_dead_zone`, `interpolation_midpoint_pareto_dominated`, `frustration_mechanics_never_entails_value_selection` | 混合物升高的是**总受挫标量**而由另点 **`(0, 1)`** 分键帕累托支配中点；相邻环基态平坦插值 `6160/6160`；`WALL-T3` 无块立方图双边簇 `0/35` 救回；L1 `hammingDistance` 为等长匹配计数 |
| **`T4` 动态六字门** | `DynamicSixWordMechanism`（L1 `[]`） | `coarse_obs_score_admits_counterfeit_capture`, `coarse_obs_separates_iff_some_score_prefers`, `coarse_surface_score_captured_by_every_counterfeit`, `static_partial_proxy_defeated_by_goodhart_hidden_drain`, `static_proxy_saturates_without_graded_weight`, `dynamic_six_gate_preserves_confluence_under_bounded_lag`, `dynamic_six_gate_viable_iff_headroom_margin`, `stealth_burst_exceeds_headroom_beats_dynamic_six_gate`, `stealth_detection_window_lower_bound`, `dynamic_six_gate_boundary_separations` | `hWindow = 2N - 1` 为输入假设参数而非门控内在推导；观测可分保证存在某分离评分，不保证一般防俘获；静态手臂无候选审计分母；`- seat` 验证未满足席位而非伪面；`WALL-T4` `delta=-1` 于第 `2N-1` 步 `80/80` 破底 |
| **`T5` 审美与学习** | `AestheticCognitiveLearningBridge`（L2 Std-3） | `final_loss_certifier_misses_acquisition`, `memoryless_loss_confuses_flat_start_and_compression_progress`, `plasticity_gain_sharp_sandwich`, `plasticity_slack_sandwich_vs_collapse_and_forgetting`, `synthetic_prefix_monitor_passes_closed_echo`, `closed_synthetic_recursion_drifts_into_huan_illusion`, `rhythmic_interleaved_consolidation_beats_single_shot_update`, `learning_persistence_leaves_value_open`, `aesthetic_cognitive_master_synthesis` | 定理联合独立载体参数；`e₀ ≠ 0` 为发散条件；H-T5-2 含未锚定臂对比降至 `61.8%`；H-T5-3 `4/80` 开放端触警且 `AUC_sym=0.782`；H-T5-4 重放混入旧数据；`WALL-T5` 测 `0.25` 预更新 MSE（`80/80` 破门，其中 `79/80` 在清洁前缀后；H=6/H=8 按题分化） |

> *合规声明（`验 ⊭` 与 `独 ⊭`）：本文全部 Lean 陈述均在 `Lean v4.30.0-rc2` 与 `check_aesthetic_cognition_mirror.py --with-tampers` / `--check-only` 下验证为严格前提条件蕴含，五座预注册实验室仅检验相应参数化/微型模型实现；绝不宣称现实文化、艺术或深度网络自动满足前提，亦绝不从任何形式动力学推导规范价值判断。*
