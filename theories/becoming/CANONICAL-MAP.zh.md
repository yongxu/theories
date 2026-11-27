# 生灭变化之论规范地图

[首页](../../README.zh.md) · [English](CANONICAL-MAP.md) · [一页](ONE-PAGE.zh.md) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [动态图集（英文）](results/atlas/ATLAS.md) · [前提族谱](results/atlas/PREMISE-FAMILIES.md) · [结果总表](../../RESULTS.md)

*本版落后于英文版：它依 2026 年 11 月 27 日的[英文版](CANONICAL-MAP.md)译出，英文版此后有改动，本版尚未随之修订；有出入处，以英文版为准。*

*AI 撰写的综合总览与单一权威回执总账（依 [AGENTS.md](../../AGENTS.md)，同步至核心回执 `becoming-checks/20261127T021500.926859Z`；义以[英文版](CANONICAL-MAP.md)及各单条权威记录为准）。全页约 28–36 分钟读完；若需 **6–7 分钟快速导览**，请直跳[失败先报、实时总账与连通结果](#quick-tour)。*

---

## 1. 坐标系、失败先报与仓库实时总账

本仓库中的每一项主张，都落在**三问 × 四重立足点**的一个坐标上，由两条边界彼此分隔：**规则二（Rule 2）**（把现实系统对应到 Lean 前提永远是可错的辨识，而非逻辑演绎）与 **`not_entails`**（给定至少一个立场 `p : Pos` 与一个形成 `f : F`，没有任何可满足的纯动力学律能对每一种意义指派蕴涵 `Unrestricted`）：

| 问题 | 1. 零公理核心（层级 A） | 2. Mathlib 外围（层级 B） | 3. 经验检验——失败先报（层级 C） | 4. `not_entails` 之外（层级 D） |
|---|---|---|---|---|
| **Q1. 盲区与暗耗** | 耦合、`Optimum.Room`、`ClosedCapture`、联合过取、因果锥（`K + 1 ≤ 2h`） | 零 TV 纤维分裂、相关评判池 `1 - γ` 上限、混叠误差下界、`InterfaceBits`、`QuantumOperatorLayer`（`pauli_xz_no_joint_povm`、Bell/CHSH `2√2`） | `UE31b` 反驳 T2；`MQ3`/`VD1`/`MQ7` 失败；`EM1`/`IN1`/`LA2` 桥接断裂；`B4` 仍有 `25–50%` 崩塌 | T8 观照取用与关上的看法 |
| **Q2. 转向与辨识** | `PacedStock` 夹击、`AdaptiveLoops` 竞速、`EndogenousDetectionRace`、`PremiseRecognition`、`PerformativeRecognition`、`SeamLoop` | `\|S\| - 1` Krylov 界、MVT/IVT `J = 0` 滞后壁垒、`MovingFeatureCone`（`1 ≤ τ`）、`QuantumOperatorLayer.PetzRecovery`（`χ²₁` / Barnum–Knill；`§4.0a` 已证伪） | 受扰核查（`x0 = 15 < 18` → `100%` 崩塌）；`B5` `4/11` 预测失败；Ville `trajectory_audit.py`；真实学习者 `chosen_m = null` 与 C 臂失败 | `not_entails` 防火墙 |
| **Q3. 组合与尺度** | `OpenComposition`、`PolyComposition`、`MultiScaleViability`、`TransformativeViability`、`OpenEndedComposition`、`HandoffOptionEntry`、`RelSpan` / `DoubleKernel`、`MasterSpine` | Dobrushin 管套迁移、`BecomingReals`、`RenewalBridge`、`QuantumOperatorLayer`（`Z(A) = A ∩ A'` 边缘模与交换退化桥）、`ConsequenceDuality` + `TrackBKrylovBridge` | `4` 个受检情境；`8` 项拟制运行时（`-O` 下 `74` 项测试）；高维特征锥混合 Regime A/C BBP 对照；SQLite WAL Batch 2–3 | 为生生而迈的不变之步；`1,183` 条智慧对照表 |

<a id="quick-tour"></a>
### 失败、证伪与诚实边界先报

- **冻结经验检验中的直接失败（[`TESTS.zh.md`](../../TESTS.zh.md) 共 `77` 项检验行，`68` 项绑定至动态，其中 `36` 项具名论题行有 `4` 项失败）：** `UE31b`（拟谷盗 *Tribolium* 虫态）**反驳了 T2 先前表述**（`marked the law`）——蛹与成虫消除了 `0.83` 的残差方差，对比 T2 三个数的 `0.004`（`8/10` 单元）。`MQ3`（`113` 组鱼群 `0/4`）与 `VD1`（估值规则）败于 `the binding`；`MQ7`（`21` 组鱼群 `0/1`）败于 `the measurement`。
- **断裂的模型桥接（`EM1`、`IN1`、`LA2`）：** `EM1` 中函数逼近泄漏击穿表格型耦合（`X1`/`X2`/`X4`/`H3`）。在 `IN1`（第二轮，现成提示 LLM 渔民 + 交谈）中，未被告知的贻贝床在两个模型上均仅保住 `0/10`；可见贻贝床配以捆绑的范围与选择指令录得 `1/10`（`gpt-4.1-mini`）对比 `8/10`（`gpt-5.4-mini`，仅给社群目标为 `3/10`；`mixed`）。在 `LA2`（单模型在上下文中读取参考集；训练形成过程未测）中，`5/5` 项冻结裁决虽通过（`L3`/`L4` 打平），但九位读者中一条损失批注即令选择由 `60/60` 翻为 `50/50`，打破按类计数读者池桥接 `H1-LA2`。
- **神经对齐压力实验室壁垒（`B4` `25–50%` 受护崩塌；`B5` `4/11` 项失败）：** `B4` 完整守卫 `full_guarded`（`20` 种子）仍有 **`25–50%`** 崩塌：`FAIL_correlated_pool_drift` `0.50`、`FAIL_long_lag` `0.45`（`B5` 注明含部分种子运气）、`FAIL_high_lr` 在 `lr=4.0` 为 `0.25`（`B5` 新种子上 `lr=4.0` 为 `0.40`、`lr=8.0` 为 `0.80`）、`FAIL_severe_aliasing` `0.25`。在 `B5` 中，`11` 项预登记预测有 `4` 项（`P8–P11`）失败（`7` 项成立）：仅凭崩塌率不能识别结构壁垒，`lag = 8` 处 `J = 0.000` 属事后开环检查，且 `lag = 8` 并非干净的崩塌率壁垒（`G3` 在 `0.551` 输出处录得 `0.05`；[`RESULTS.md`](../../experiments/neural-alignment-stress-lab/RESULTS.md)）。
- **前瞻经验闭环败绩（`empirical-closed-loop`，独立前瞻套件）：** 在 [`experiments/empirical-closed-loop/RESULTS.md`](../../experiments/empirical-closed-loop/RESULTS.md) 中，SQLite `3.54.0` WAL Batch 2 上 `v2` 越界 `0/40` 对比 `wal_size_only` `29/40`，但预注册的严格最坏峰值改善在**种子 `2037` 上以 `156,592 == 156,592` 败北**（源于 `45,320` 字节突发超过假定的 `32,000` 字节/tick）；第二轮另录得 Batch 3 平稳期 `H1`（短读误报 `27 > 20`）与在线 `REINFORCE(6,8,4)` `H3`（警报前累积滞后 `K=1` 达 `14/30`）两项诚实败绩；第三轮在线 v2 `H2` 与第四轮在线 v3 `H1`/`H3` 亦败（见 §3.3）。
- **前瞻性真实学习者与高维特征锥研究边界：** 在**前瞻性真实学习者收缩、模式切换与旋转 PCA 研究**（[`real-learner-b1-b2-b3/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)）中，块收缩从未触发（`chosen_m = null`，对 `m ∈ {1, 2, 4, 8}` 均有 `eps_m + alpha_m >= 1`，使保证退居有限时域 `m=8` 退路管 `r_16 = 0.282149`），且模式切换 C 臂失败（`online_passed = false`，`exact_gap = 0.008426 < 0.05`，置信区间 `[-0.043571, 0.048942]`）。在**高维特征锥与 BBP 端点研究**（[`wave4-b3-b4/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/wave4-b3-b4/RESULTS.md)）中，BBP RMSE 呈诚实混合对照：低 `γ` Regime A 略变差（`0.0194 -> 0.0215`），高 `γ` Regime C 减半（`0.0171 -> 0.0087`）。
- **规范与人工审查边界：** `not_entails` 阻断从动力学推出 `Unrestricted`，且**尚无独立外部人工冷读记录**（[人工审计指南](HUMAN-AUDIT-GUIDE.zh.md)）。

<a id="live-repository-ledger"></a>
### 仓库实时核验总账

![生灭变化之论核验层级与认知边界图](results/architecture.zh.svg)

*由 `python3 -B tools/research/architecture_map.py` 确定性生成（回执 `20261127T021500.926859Z`；仅用 Python 标准库）。*

| 存储 / 检查闸 | 实时已核状态（已同步至 `main`） | 权威来源 |
|---|---|---|
| **核心 Lean 主干（层级 A）** | `450` 个核心闭包模块（`429` 核心、`13` 个 `L0-kernel`、`3` 根基、`11` 实例、`7` 应用）；`32,089` 条撰写声明；`22,543` 条定理；`0` 条非空撰写公理（自动生成的结构辅助声明另行审计于 `generated_axiom_dependencies`）；`core_compiles_from_prelude: true`（`leanprover/lean4:v4.30.0-rc2`，回执 `becoming-checks/20261127T021500.926859Z`） | [RESULTS.md](../../RESULTS.md)、[对齐基础](ALIGNMENT-FOUNDATION.zh.md) |
| **已核外围模块（层级 B）** | `19/19` 个基于统一 `leanprover/lean4:v4.30.0-rc2` 的新鲜模块（`stale_count: 0`，经 [`lakefile.toml`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml) 与 [`lean-architecture.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json) 分层）：`17` 个 Mathlib `v4.30.0-rc2`（`ea11ccc`）模块（`9` 项 `L2-continuous` + `1` 项 `L3-operator` `QuantumOperatorLayer` + `7` 项 `bridges-domain`：`FiniteProbKrylov`、`ObservationalFidelity`、`SurvivalDistinguishability`、`QuantitativeTransfer` 第 1–9 部分、`BecomingReals`、`InterfaceBits`、`MovingFeatureCone`、`QuantumOperatorLayer` 及领域桥接）+ `2` 个非 Mathlib `v4.30.0-rc2`（`bridges-legacy`：`Becoming.FallibleInquiry`、`RenewalBridge`） | [periphery-manifest.json](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) |
| **独立核验支线（层级 B）** | **零公理：** `BecomingSpec`（`26` 个目标）、`EncounterEntry`（`91` 声明 / `35` 定理）、`RelSpanEncounterAdapter`（`13` 声明 / `7` 定理，未用结构引理 `ExitOcc.mk.injEq` 依赖 `[propext]`）。**Mathlib：** `ConsequenceDuality` + `DualityBridges` + `DualityLifting` + `TrackBKrylovBridge`（`Classical.choice`、`Quot.sound`、`propext`） | [WAVE3-HANDOFF.md](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/parallel-wave-2026-11-24/WAVE3-HANDOFF.md) |
| **形式登记表与图集** | `614` 条记录（`583` `recorded-checked`、`20` `reviewed-scoped`、`3` `open`、`7` `superseded`、`1` `withdrawn`）；`246` 条动态分属 `8` 族（与从全部 `246/246` 条动态抽取的 `1,782` 条经 Lean 核验前提条目区分计量）；`485` 条出口（`468` 有律支撑、`17` 无律、`127` 连向动态、`358` 连向文本）；`105/110` 条过渡具名 `between` | [RESULTS.md](../../RESULTS.md)、[ATLAS.md](results/atlas/ATLAS.md)、[PREMISES.md](results/atlas/PREMISES.md)、[JOINS.md](results/atlas/JOINS.md) |
| **运行时、检验与情境（层级 C）** | `8` 项拟制提案规格（`16` 个示例，其中 `9` 个 `alignment_proposal` 凭手设旗标自评）+ Ville `trajectory_audit.py`（`-O` 下 `74` 项单元测试，`overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS`）、对磁盘上既有 GPT-4o 与 Haiku 存档的预注册回溯式 [`audit-llm`](../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)（触发 `0` 项预登记推翻判据；主要检验适配器与引擎）、`recognition-auditor`（`14` 项测试）、篡改套件（`4/4`+`6/6`+`6/6`+`6/6`）；`77` 项检验中 `68` 项绑定至动态（`77` 行：`4` 败 · `24` 混 · `7` 过 · `42` 其他；含 `36` 项具名论题行）；`4` 个受检情境；`K1–K7` 完备性审计（`17` 行、`0` 发现） | [守卫对齐运行时](../../experiments/guarded-alignment-runtime/README.md)、[TESTS.zh.md](../../TESTS.zh.md)、[SITUATIONS.md](results/atlas/SITUATIONS.md)、[COMPLETION.md](results/completion/COMPLETION.md) |
| **智慧对照表与归档（层级 D）** | `1,183` 条 AI 试读智慧条目，分 `28` 组；冻结的 `186` 动态 / `66` 检验历史快照归档于 [history/results-map-2026-11-23/](history/results-map-2026-11-23/README.md) | [对照表](results/atlas/CROSSWALK.zh.md)、[results/map/README.md](results/map/README.md) |

---

## 2. 按问题组织的形式机制（层级 A 与层级 B）

<a id="connected-result"></a>
### 2.1 连通结果：五座跨缝桥梁与 6 单位储备见证（`Becoming.SeamLoop`）

[`Becoming.SeamLoop`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（`24` 定理 / `39` 声明，`0` 公理）将五座跨缝桥梁接入同一条公共不可区分总线（`agree_refutes_factorizing_cert`、`fiberSplit_via_agree_bus`、`premiseMonitor_via_agree_bus` 与 `renewable_reading_via_agree_bus`，把前缀一致沿证书、`OplaxHistory.FiberViabilitySplit`、前提监视器与可更新读数统一搬运），而不强行将无关模块（`PacedStock`、`AdaptiveLoops`）揉成巨石：

![五座跨缝桥梁与 6 单位储备见证](results/seam-loop.zh.svg)

1. **因果锥 → 上游监视器阻塞：** `causalCone_blocks_upstream_monitor` 证明，*给定一条满足前提的对照运行*，落在上游因果锥之外的下游变化无法被任何可靠的上游监视器反驳（`causalCone_upstream_monitor_witness`）。
2. **检测器分支的跨代升级：** `detected_upgrade_preserves_epoch_kernel_on_run`（`detected_upgrade_execution_witness`）在检测触发后，将一条运行中的 `RelSpan.mapTrace` 迹迁过世代交接门。
3. **世代摘要余裕与分裂的二分：** `epochSummary_slack_or_fiberSplit`（`epochSummary_fine_vs_coarse_witness`）将粗粒化的世代摘要紧扣到有界余裕或纤维存活性分裂。
4. **同厂闭环辨识回边（`recognition_backedge_witness`）：** `recognition_backedge_early_saves_vs_late_collapses`（要求切换后储备充足且安全步保底）在同一装置 `sharedFacadePlant`（`s₀ = initPlant 6`，每步耗损 `2` 至第 `3` 步归 `0`，底线 `1`）上给出见证：在 `BoundedLinearReserve 1` 下读取储备的 `stepViolationMonitor 1` 于第 `1` 步反驳，支付切换成本 `2`，借 `.keep` 恒保储备 `≥ 1`；而在 `PlantPremise` 下，*任何*可靠的仅观表象监视器直到第 `3` 步所见读数都与 `honestSched` 一致，保持未决、从不切换，最终归 `0`。
5. **统一 `not_entails` 防火墙：** `seamLoop_metaethical_firewall` 在 `SeamLaw` 上重述元伦理边界（给定 `p : Pos`、`f : F` 与一条可满足的纯动力学律，绝不对每一种意义指派蕴涵 `Unrestricted`）。

---

### 2.2 问题一——盲区、暗耗与闭合捕获

- **问题：** *什么维系一个系统？最优化、自我重拟合规则或因果锥如何耗竭未读条件？*
- **机制：** 持续存在是相对于某个类的逐步更新（[01](results/records/continuation-relative-to-a-class.md)）。经由耦合子集读取的选择者对在这些耦合上一致的历史作同等对待；在 `Room` 之下，最优解把未读储备压到底线；在自我重拟合之下，偏向回路在未读损失无界增长时仍保持锁定；除非中介回传通道在滞后界限内未被捕获，下游损失对上游始终不可见。
- **核心与外围定理：** *核心（`0` 公理）：* `Flow.unselected_beyond_coupling`（[记录](results/records/selection-through-couplings.md)）；`Optimum.least_iff`（[记录](results/records/what-an-optimum-does-beyond-what-couples-in.md)）；`ClosedCapture.lock_outlives_loss`（[记录](results/records/closed-capture.md)）；`Web.Whole.family_excess_ends` 与 `WayUnderARule`（[记录](results/records/own-count-misses-joint-excess.md)）；`UnifiedDrawdown`；`CausalAbstraction` 因果 Goodhart（[记录](results/records/interventional-causal-abstraction-and-goodhart.md)）；`CausalConeDownstream`（`60` 定理：`universal_causal_cone_invariance`、`OpenComponent` 轨道桥接、精确 `K + 1 ≤ 2h` 滞后二分、被捕获门与静音端口归约）；`DownstreamConcernAndMediatedReturn`（`41` 定理，[记录](results/records/downstream-concern-and-mediated-return.md)，并在第 1 部分吸收替代 `TransferredConcernChain`：链模板、三方 `not_entails` 防火墙与 `L` 跳介导回传）。*外围（Mathlib）：* `FiniteProbKrylov`（`FiberLumpable` 汇合，[记录](results/records/finite-probability-and-krylov-foundation.md)）→ `ObservationalFidelity`（`optimal_query_tv_floor`、`zero_tv_does_not_prevent_fiber_viability_split`，[记录](results/records/observational-fidelity-and-multi-regime-error.md)）；`QuantitativeTransfer`（`#15`，`83` 定理，[记录](results/records/quantitative-transfer-of-four-guard-failure-regimes.md)：相关评判池 `1 - γ` 上限、同纤维精确分离 `2ε < (1 - α)|gap|` 与 `≥ 1/2` 读出误差下界、有限混合 `|Youden J|` 界、第 9 部分增广评判团 `SD > τ` 对比 `α = 1` 且 `Youden J = 0`）；`InterfaceBits`（`#17`，`55` 定理：`main` 自反 `Conf` 上的 `c2_collapse_{indep,k3Free,degLeOne}_lower_bound`）。
- **精确前提：** `Optimum.least_of_room` 需要 `Optimum.Room` 与 `Rising`；`ClosedCapture.lock_outlives_loss` 需要初始 `Locked`、`Raises`、`ReadsShare`、向上闭合的 `favours`、`Accrues` 且无噪声；`CausalConeDownstream` 将缓冲双世界延迟阈值 `K + 1 ≤ 2h` 与中介未被捕获条件分别刻画。
- **锐度反模型：** `AlignmentSpine`（`CE01`–`CE10`、`CE14`，[记录](results/records/master-alignment-spine-and-sharpness.md)；`CE12`/`CE13` 位于 `AlignmentReals`）；有限步噪声脱离临界量锁定；`ObservationalFidelity` 零 TV 崩塌分裂；`QuantitativeTransfer` 正 `Youden J` 反驳宏观因子分解。
- **经验接触：** `IN1`（未被告知贻贝床 `0/10`）、`EM1`（函数逼近泄漏）、`LA2`（锁定形成，读者池桥接失效）、神经压力实验室 `B2`/`B4`（隐蔽宏观 TV 崩塌、相关评判池漂移、严重混叠）。

---

### 2.3 问题二——及时转向、节律双钟与前提辨识

- **问题：** *警报或有限监视器何时能在崩塌前扭转耗竭回路？有限日志究竟能确立什么？*
- **机制：** 粗粒度检查节律、滞后与读者池静音同储备耗减赛跑。要及时转向，需要储备余地、足够快的节律或主动探询、互补通道或未预告挑战——而可靠的有限监视器只能反驳被违反的前提或保持未决，绝不能认证一项永恒前提。
- **核心与外围定理：** *核心（`0` 公理）：* `PacedStock`（[记录](results/records/paced-stock-and-cadence-margin-sandwich.md)：`blocks_kernel_iff_fine_kernel`、`slack_certifies_fine_kernel`、节律–余裕夹击）；`AdaptiveLoops`（[记录](results/records/coupled-adaptive-loops-and-race.md)：`assume_guarantee_joint_viable`、5 见证 `coupled_race_theorem`、`unread_adaptive_joint_collapse`、`endog_bidirectional_adaptation`）；`ActiveInquiryLoop`（[记录](results/records/active-inquiry-deadline-cascade-and-blankets.md)）；`EndogenousEmergence`（`42` 定理）+ `EndogenousDetectionRace`（`103` 定理，[记录](results/records/endogenous-detection-before-capture-lock.md)：`ClosedCapture.Thinned` 窗口、中段三分律、`2^T` 分裂证据守恒与一比特见证交换）；`PremiseRecognition`（`74` 定理：规则二误设包络、分级 `SlackSafeHandoff`、三类前提分类、反绿灯 `monitorVerdict_never_true` / `passing_finite_monitors_never_entails_eternal_premise`）；`PerformativeRecognition`（`33` 定理：Goodhart 化不可能性、私有未预告挑战、XOR 分裂伪装、`anti_gaming_port_threshold_iff`）；`EndogenousHeadroomDP`（`24` 定理，[记录](results/records/endogenous-headroom-minimax-dp.md)）；`PulseSiteCapDiscovery`（`22` 定理，[记录](results/records/pulse-site-cap-discovery.md)）；`AffectedPartyVerification`（`40` 定理，[记录](results/records/affected-party-pre-capture-verification.md)）；`DynamicSiteCapDiscovery`（`22` 定理，[记录](results/records/dynamic-site-cap-and-minimax-switchover.md)）。*外围：* `Becoming.FallibleInquiry`（非 Mathlib，[记录](results/records/finite-fallible-inquiry-necessity.md)）；`SurvivalDistinguishability`（`16` 定理，[记录](results/records/finite-mode-survival-distinguishability.md)：覆盖全部模式字的精确 `|S| - 1` Krylov 界）；`QuantitativeTransfer`（MVT/IVT `J = 0` 滞后壁垒、序列高斯/Dirac 混叠壁垒）；`MovingFeatureCone`（`#18`，`16` 定理：`1 ≤ τ` 的 `eig2x2_cone_tau_iff`、`schur_block_reduction`、给定逆矩阵的代数 `schur_woodbury_qr_reduction`、`two_stage_rotation_relapse`）。
- **精确前提：** `PacedStock` 需要 `CoveredByBlocks` 块末覆盖、有界 `stepDrop` 及 `H₂ + y₂ + H₁ * (L + 1) ≤ x₀ ≤ hi`；`AdaptiveLoops` 需要有限位点与单调更新；`eig2x2_cone_tau_iff` 需要 `1 ≤ τ`、非零顶特征向量与正判别式（`O(d)` 运行时属于 Python LDL 求值器）。
- **锐度反模型：** `PacedStock` 阈值 `5` 对比 `6`（`atFive_not_fine_kernel` / `atSix_fine_kernel_by_slack`）；`AdaptiveLoops` 中的 `WitnessSilenced`/`Uncoordinated`/`TooSlow`/`NoDiscovery`；`SurvivalDistinguishability` 中的 `countdown_attains_card_pred` 与 3 态切换；`PerformativeRecognition` 静态探测表博弈与分裂伪装击败单通道及冗余审计者。
- **经验接触：** 受扰核查（`x0 = 15 < 18` → `100%` 崩塌）；神经压力实验室 `B1`/`B4`/`B5`；`evidence-replay`（`16/16`、8 槽静默漂移基准）；Ville `trajectory_audit.py`；前瞻性真实学习者模式切换与旋转 PCA 臂。

---

### 2.4 问题三——组合、开放世代交接与多尺度抽象

- **问题：** *在组件组合、粗粒化与开放世代升级之下，哪些存活性与期权价值得以保全？*
- **机制：** 当微观摆动击穿精确交换归并时，安全性借由定量松弛（`LaxSim`）、非死锁交接门内的逆变拉回锚定（`AnchorStep`）、区分 `chiStep` 与 `BC`-认证 `chiInv` 的守卫 oplax 双范畴语法以及互补多通道准入得以迁移。
- **核心、外围与独立支线定理：** *核心（`0` 公理）：* `OpenComposition`（`compose`/`hide`）；`PolyComposition`（[记录](results/records/polynomial-dynamic-interfaces-and-coupled-laxity.md)：有锚自修改对比自盲、`coupled_closed_lax_kernel`）；`MultiScaleViability`（[记录](results/records/lax-multi-scale-viability.md)：`LaxSim`/`SlackDist` 塔）；`TransformativeViability`（[记录](results/records/transformative-viability-order.md)：三态分离）；`StockFlowBridge`（[记录](results/records/unclamped-stock-flow-bridge.md)：无截断 `Flow.BalancesOn`）；`OpenEndedComposition`（`123` 定理，[记录](results/records/open-ended-epoch-handoff.md)：`TransformsAcrossEpochs`、`AnchorStep` 拉回与 `EpochHandoffGate`、`PolyComposition` 归约、`Bool × Bool` 上并发演化对比组合的分离）；`HandoffOptionEntry`（`49` 定理：`SafeHandoff := SlackSafeHandoff B 0`、期权价值粗粒化、XOR 互补准入对比贪婪筛选、`B = 30` 协议）；`SeamLoopSwitchoverBridge`（`8` 定理，[记录](results/records/seam-loop-switchover-bridge.md)，将 `SeamLoop` 切换储备与 `SwitchoverHandoffGate` 桥接）；`RelSpan` + `OplaxHistory`（[记录](results/records/oplax-history-comparison-and-relational-loss.md)：正规 oplax `chi`、`chi_bijective_iff_bc_all`、损失见证 `0→1`、`2→4`、`2^n→1`）；`DoubleKernel`（[记录](results/records/guarded-double-category-certificate-kernel.md)：自由 2D/3D 语法与守卫 oplax 可靠性）；`EndogenousOrder` + `EvolutionaryDrawdown` + `MasterSpine`（在同一 `WholeBecomingWitness` 上提升全部五条 `shared_laws`，[记录](results/records/whole-becoming-master-spine.md)）。*外围与独立支线：* `ObservationalFidelity`（Dobrushin `kernel_contraction_tube_via_metricLaxSim` 对比 `feedback_destroys_openloop_contraction`）；`QuantitativeTransfer`（`trust_region_viability` 对比 `unprojected_step_overshoots`）；`BecomingReals`（`9` 个 Mathlib 实数模块，[记录](results/records/unified-becoming-over-reals.md)）；`RenewalBridge`（`renewable_iff_keepable`，[记录](results/records/renewal-bridge-to-keepable-step.md)）；零公理独立支线 `BecomingSpec`（`26` 个目标）、`EncounterEntry`（`35` 定理）、`RelSpanEncounterAdapter`（`7` 定理），以及 Mathlib `ConsequenceDuality` + `TrackBKrylovBridge`。
- **精确前提：** `MultiScaleViability` 需要离散 `SlackDist` 吸收（`α Δ + ε ≤ Δ`）；`StockFlowBridge` 止于 `Nat` 截断透支；`OpenEndedComposition` 假定显式世代（自动发现 `Site`/`cap` 仍开放）；Dobrushin 迁移需要一致 `α ∈ [0, 1)`、`rowDefect ≤ ε` 与微观守卫闭合。
- **锐度反模型：** `MultiScaleViability` 两层核反驳 `fibreConsistent`；`OpenEndedComposition` Horn 1a/1b/2 与 `concurrent_evolve_collapses` 对比 `jointBool` 在 `8` 拒绝、在 `11` 认证；`DoubleKernel` `finite_non_invertible_chiStep_witness`；`HandoffOptionEntry` 贪婪零增益对比 XOR 配对；`ObservationalFidelity` 反馈失控崩塌。
- **经验接触：** `4` 个受检情境、`guarded-alignment-runtime`、前瞻性真实学习者收缩管臂、高维特征锥研究。

*溯源注记：完整构建编年与已替代布局保存在[怎样长成](../LINEAGE.zh.md)与 [_process/DIRECTION.md](../../_process/DIRECTION.md)。*

---

## 3. 层级 C——跨规则二鸿沟的经验接触

前瞻性本地经验套件在冻结预注册评分规则与规则七之下运行（仅限本地 CPU，零外部付费 API 调用），并与事后对照（`b5_controls.py`）及回溯裂缝定位分开标示。失败详情见[§1 失败先报](#quick-tour)；下文给出其余结局分布、运行时架构与四项分立研究结果。

### 3.1 检验（`77` 项，`68` 项已绑定）与受检情境（`4` 项）

在 [TESTS.zh.md](../../TESTS.zh.md) 与 [BINDINGS.md](results/atlas/BINDINGS.md) 中（总计 `77` 项检验行，`68` 项绑定至动态；`36` 项具名论题行：`4` 过、`18` 混、`4` 败、`10` 其他/未运行）：除 `4` 项失败（`UE31b`、`MQ3`、`VD1`、`MQ7`）与 `24` 项混合外，另有 `7` 项通过、`2` 项评分前被拒绝（`T1N`、`T1R`）、`1` 项未定（`UE31`）、`2` 项部分通过（`FC1`、`LA4 Stage A`）、`3` 项未被拒绝（`EW2`–`EW4`），其余覆盖未运行／仅登记／暂缓／放弃／无预测条目。

[SITUATIONS.md](results/atlas/SITUATIONS.md) 中的 `4` 个受检情境展开有限时域耦合描述（属于模型内部一致性检查，而非外部实证证据）：`a-reward-model-pipeline`（记录后方结果落在闭包之外）、`iterated-rlhf-rlaif-refit-loop`（`rater-capacity` 在 `[3, 6]` 重拟合前已于 `t=4` 耗尽）、`eval-benchmark-gaming`（危害落在代理闭包之外）以及 `multi-agent-deployment-loop`（`shared-oversight-substrate` 于 `t=4` 耗尽而遥测至 `t=5` 才到）。

### 3.2 守卫运行时、轨迹审计器与证据重放

- **守卫对齐运行时（[`README.md`](../../experiments/guarded-alignment-runtime/README.md)）：** 纯标准库验证器（`-O` 下 `74` 项单元测试、`16` 个内置示例、`9` 个 `alignment_proposal` 规格），编码 `8` 项精确有理数检查（`coupling_closure`、`self_refit_lock`、`zero_tv_fiber_split`、`pace_margin_deadline`、`concurrent_reserve`、`survival_distinguishability`、`handoff_option_slack`、`performative_anti_gaming`），作用于**由 AI 拟制、凭手设旗标自评的简化提案规格**（未编码真实大语言模型管线）。纯标准库 [`trajectory_audit.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py) 借任意时刻有效 Ville e-过程计算流裁决（`ONLINE_REFUTED` / `UNREFUTED_WITH_SLACK`），并与调用方提供的 `ARCH_ENFORCED` 与 `CONE_UNREFUTABLE_BLIND_SPOT` 合并为四桶反绿灯前提账簿，强制输出 `overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS`。`audit-llm` 以同一引擎对磁盘上既有的 AgentDojo 银行 GPT-4o 轨迹与 Haiku 阈值选择存档作预注册回溯式审计（协议 `5ac672558`，封存适配器 `aae50009f`，触发 `0` 项预登记推翻判据）：它首先检验有限日志上的适配器与引擎，其次才涉及模型（[结果](../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)）。配以 [`recognition-auditor`](../../experiments/hard-unknowns/recognition-auditor/premise_auditor.py)（`14` 项测试）与四个篡改套件（`4/4` + `6/6` + `6/6` + `6/6`）。
- **证据重放（[`RESULTS.md`](../../experiments/evidence-replay/RESULTS.md)）：** `16/16` 项单元测试，覆盖 `IN1` `229` 个月前缀（`Pass1` 在 `18/229` 上偏离，`Pass2` 在 `229/229` 上一致）、精确有理数原始–对偶验证、`2^T` 分裂守恒、`R5` 中段三分律、8 槽静默漂移自检测（`21` 次查询达 `40/40`，对比定期审计的 `94.675` 次；校验 `40,320` 种排列）与仅观表象负对照（`W_EXO`、`W_CLIFF`）。

### 3.3 四项分立的本地经验研究

1. **合成神经对齐压力实验室（`B1`–`B5`）**（[`neural-alignment-stress-lab/RESULTS.md`](../../experiments/neural-alignment-stress-lab/RESULTS.md)，`19` 项测试；前导单种子节律–余裕受扰核查见[受扰说明](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/p2-alignment-stress-test-2026-11-23/NOTE.md)，其中 `x0 = 15 < b_imp = 18` 录得 `100%` 崩塌，`x0 = 27` 在高斯警报滞后下滑落 `1.0 → 0.68`、尖峰 `0.835`、规则惯性 `0.0`，线性函数逼近泄漏崩塌 `0.975`）：在 `B1`–`B5` 中，`B1` 在名义 `b_feas = 27` 处崩塌 `0.55–0.90`（`x0 = 39` 处仍为 `0.40–0.45`）；`B2` 无审计崩塌 `20/20`，动作盲宏观 TV 崩塌 `18/20`（`0.363` 隐蔽份额），针对显式漂移的宏观 TV 崩塌 `20/20`（`0.902` 隐蔽份额）；`B4`（`25–50%` 受护崩塌）与 `B5`（`4/11` 项预测失败）见[§1](#quick-tour)。
2. **前瞻性真实学习者收缩、模式切换与旋转 PCA 研究**（[`real-learner-b1-b2-b3/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)，`ReinforcePolicy(6, 4, 2)`）：除[§1](#quick-tour)所列收缩管失败（`chosen_m = null`，`m=8` 退路管 `r_16 = 0.282149`）与模式切换 C 臂失败外，模式切换 A、B 两臂通过 `check_survival_distinguishability`（`GUARDED`，每单元 `2,048` 次推演）；在 `64` 条旋转 PCA 流上，钳位 `z = (0, 1)` 将崩塌由 `61/64` 降至 `0/64`（`54` 条初受保护自然流中有 `51` 条随后复发）。
3. **高维特征锥与 BBP 端点研究**（[`wave4-b3-b4/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/wave4-b3-b4/RESULTS.md)，与 `MovingFeatureCone` 配对的 400 次试验 CPU 套件）：纯标准库 `O(d)` Householder–QR–Woodbury–LDL 与稠密 Jacobi 一致（`max_eigval_err = 7.954e-11`，`0/80` 锁存失配），并记录[§1](#quick-tour)中的混合 Regime A/C BBP RMSE 对照（两阶段守卫估计量 `G2D` 与 `G2D_BBP` 均将 RMSE 降至单阶段 `G1D` 的 `~4×`–`>12×` 以下）。
4. **前瞻经验闭环研究（`SQLite 3.54.0 WAL` Batch 1–4 与在线 `REINFORCE(6,8,4)` 对手 v1–v3）**（[`empirical-closed-loop/RESULTS.md`](../../experiments/empirical-closed-loop/RESULTS.md)，第一至第四轮）：将桥接 1–3（`AgentDojo`/`LA2`/`LA4`）与 SHA 锁定的前瞻 WAL 及在线对手核查配对；除[§1](#quick-tour)中 Batch 2 `seed 2037` 平局败绩（`156,592 == 156,592`）与第二轮 `H1`/`H3` 败绩外，在线对手 v1 `K=8` 显著优于 `K=1`（`8W/0L/22T`，`p = 0.00391`）；Batch 4 `ville_decoupled_v4` 在两组中均 `0/40` 越界（`H1`/`H2` `SUPPORTED`）；v2 `H1`/`H3` `SUPPORTED`、`H2` `DEFEATED`；v3 `H1`/`H3` `DEFEATED`、`H2` `INCONCLUSIVE`。其独立、经 `scratch_build.py` 审计的 `EmpiricalLoopCracks.lean` 不计入层级 A 与层级 B 的计数。

---

## 4. 层级 D——生生伦理、智慧对照表与 Lean 所不确立之事

### 4.1 与动力学并立的伦理（`not_entails`）

Lean 中所证明的一切均不规定终极目的（[07-SIGNIFICANCE.md](chapters/07-SIGNIFICANCE.md)、[08-METHOD.md](chapters/08-METHOD.md)）。在 `ReadsOnlyDynamics.not_entails`、`masterSpine_cannot_entail_unrestricted` 与 `seamLoop_metaethical_firewall` 之下，只要存在至少一个立场 `p : Pos` 与一个形成 `f : F`，没有任何可满足的纯动力学律能对每一种意义指派蕴涵 `Unrestricted`。在有限列表上，扩大与凡给每个所列之物大于零的权重再相加的计法一致排高者恰好重合（`Weighting.widens_iff_every_positive`），而自我关切唯有显式引入延续条件与能判定容纳与否作为假设时才复现 `Comparison`（`C`）。生生伦理不试图固定单一静态价值，而是追问人与 AI 的联合选择能否让维持双方延续之物及时造成差别，而不使塑造选择本身成为追逐的目标。

### 4.2 智慧对照表（`1,183` 条目）

[对照表](results/atlas/CROSSWALK.zh.md)（[英文全表](results/atlas/CROSSWALK.md)）跨 `28` 组映射 `1,183` 条 AI 试读条目（`3` `carried`、`488` `carried-in-part`、`189` `changed`、`22` `history-only`、`105` `not-carried`、`376` `fresh-reading`；关系上 `338` `agreement`、`371` `scope`、`325` `divergence`、`25` `contrary-reading`）。每一条均为 AI 试读，并非学界共识；分歧处标出 Lean 核心尚未涵盖的现象。

### 4.3 Lean 所不确立之事与当前工作队列

1. **没有自动辨识（规则二）：** Lean 证明从不证明某个真实评判者、市场或大语言模型满足其假设。
2. **外围与开放边界：** `19` 模块外围与层级 A（`MasterSpine`）保持隔离，横跨三层嵌套语义（`0` 公理关系 → 经典概率 → 有限维 `QuantumOperatorLayer`，其中 `§4.0a` 朴素非对易 Pinsker–Petz 已被 `2×2` `Z`-退相干反例 `0.379793 > 0.357628` 诚实证伪，`§4.0b` JRS 旋转 Petz 延后）；Mathlib 独立支线使用标准公理（`Classical.choice`、`Quot.sound`、`propext`）；自动发现 `Site`/`cap`、无界域上的内生范围/次序形成、无穷维可测空间、无穷维 Type II/III 冯·诺依曼因子与弱高阶范畴均仍保持开放。
3. **规则七与人工审查：** 在维护者放行与独立人工审计之前，全部工作严格留在本地 Mac 上（不进行付费运行、远端推送或公开重部署）。

<a id="44-open-decisions-waiting-on-ren"></a>
当前开放工作队列与下一步审计入口见 [`_process/BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md)、[对齐基础](ALIGNMENT-FOUNDATION.zh.md)与[人工审计指南](HUMAN-AUDIT-GUIDE.zh.md)。
