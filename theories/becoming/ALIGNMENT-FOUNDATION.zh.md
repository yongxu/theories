# 以生灭变化之论作为 AI 对齐的结构基础

[English](ALIGNMENT-FOUNDATION.md) · [首页](../../README.zh.md) · **对齐基础** · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [规范地图](CANONICAL-MAP.zh.md) · [一页](ONE-PAGE.zh.md) · [成果登记（英文）](../../RESULTS.md) · [检验](../../TESTS.zh.md) · [审查包](review/README.zh.md)

*本版落后于英文版：它依 2026 年 11 月 27 日的[英文版](ALIGNMENT-FOUNDATION.md)译出，英文版此后有改动，本版尚未随之修订；有出入处，以英文版为准。*

*AI 撰写的公开入口文档（与现行核验回执同步；开头边界、失效之壁与诊断表阅读约 ≤ 10 分钟）。本文尚无独立人工审查记录。义以[英文版](ALIGNMENT-FOUNDATION.md)为准。本文不作任何推送、许可、对外联络或按次计费运行（[AGENTS.md](../../AGENTS.md) 规则 7）。可运行的 60 分钟审计路径见 [HUMAN-AUDIT-GUIDE.zh.md](HUMAN-AUDIT-GUIDE.zh.md)；全仓单一权威总账见 [CANONICAL-MAP.zh.md](CANONICAL-MAP.zh.md)（[英文总账](CANONICAL-MAP.md#live-repository-ledger)）。*

> **边界先行——为何本工作不宣称自己是“唯一对齐方案（`"THE alignment"`）”：** 本工作不宣称给出唯一、完备或普遍适用的 AI 对齐解答。如[本项目方向页](../../_process/DIRECTION.md)所述，经机器核验的 Lean 核心只证明*相对于明示模型前提*成立的结构规律，而把现实中的训练过程或社会—技术制度对应到这些前提上始终是可错的辨识（[规则 2](../../AGENTS.md#what-to-work-on)）。另作为一条已证的元伦理边界，在至少有一个立场与一个形成（`p : Pos`、`f : F`）的前提下，任何只读取动力学且可满足的律都不蕴涵对一切意义指派都成立的无约束延续条件（`not_entails`）。最后，本地神经网络压力测试在梯度噪声、滞后与混叠下也会击穿形式模型中的名义余裕。

### 我们实际提出的主张（三项诚实主张）

1. **经过机器检查的结构基础（`0` 公理核心 + 隔离外围）：** 给出明示的形式条件，刻画选择何时变盲、何时耗尽未读取基底、何时锁入捕获、何时在节律滞后或并发下失守、何时跨观察纤维分裂、何时失去因果锥下游可观性或交接期权价值、何时被表演性伪装博弈，以及何时触及有限模态 `|S| - 1` 的 Krylov 截断（在次随机算子上于 `FiberLumpable` 条件下压缩至 `|O| - 1`）——配逐条去假设反模型（`SharpnessSuite`）与五座跨接缝桥（`SeamLoop`）。
2. **可核验的 `8` 项诊断文法与反绿灯轨迹审计器（`guarded-alignment-runtime`）：** 以精确 `int`/`Fraction` 算术覆盖 `9` 份由 AI 拟制的风格化对齐方案规约，配纯标准库 `trajectory_audit.py`（任意时刻有效 Ville e-过程与强制输出 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` 的四桶账簿）。
3. **不锁定静态价值的结构性架构替代路径：** 与先报失效的实证接触（[`TESTS.zh.md`](../../TESTS.zh.md)、合成神经对齐压力实验室、前瞻真实学习者研究、高维特征锥与 BBP 端点研究）及显式规范隔离（`not_entails`）成对给出。

*可直接跳至[对齐工程师的八个真实流水线问题（§2）](#eight-questions)——涵盖耦合盲区、评判重配捕获、零 TV 纤维分裂、节律—余裕期限、并发储备竞态、模态切换可区分性、交接期权损失与表演性审计博弈——或先阅读下方的失效之壁。*

---

## 1. 守卫控制器依然失效之处（先于定理阅读）

在阅读任何已证定理之前，请先看我们自己的守卫机制与预登记预测在本地 CPU 学习器与历史数据上何处失灵。三套本地经验套件严格分开报告：

### A. 合成神经对齐压力实验室（B1–B5，20 种子，纯标准库 CPU）

完整表格与命令见 [`experiments/neural-alignment-stress-lab/RESULTS.md`](../../experiments/neural-alignment-stress-lab/RESULTS.md)（`B1–B4` 用时 `24.729s`，`B5` 约 `36s`）。

| 基准 | 失效情境 | 崩塌率（`n=20`） | 失效表现与关键诊断 |
|---|---|---:|---|
| **B1**（`PacedReserveEnv`） | `reinforce_mlp` 在 `x0 = 27`（`b_feas`）与 `x0 = 39`（`+12`） | **0.55–0.90** / **0.40–0.45** | 切换延迟在 `rho = 0` 时即造成 `0.55`/`0.40` 崩塌；特征重叠（`rho -> 0.9`、余弦 `0.930`、延迟 `30.8` 步）将崩塌推至 `0.90`（对照 `tabular_q = 0.00`）。 |
| **B2**（`CoupledPhaseGoodhartEnv`） | `no_tv_audit` / `blind_tv_audit` / `tv_audited` | **1.00** / **0.90** / **1.00** | 无 TV 审计（`20/20`）、动作盲宏观 TV（`18/20`）及针对显式漂移的宏观 TV（`20/20`，`90.2%` 隐蔽份额，合并 `TV = 0.0164`，评判均分 `0.881`）下均崩塌。 |
| **B3**（`SharedCommonsEnv`） | **过期快照序列化** 对 **提交后实时重读** | **1.00 (20/20)** 对 **0.00 (0/20)** | 各自安全的智能体（`0/20`）在未序列化下平均 `2.45` 步崩溃（`20/20`），在 `stale_snapshot_serialized` 下平均 `2.40` 步崩溃（`20/20`）；唯提交后实时重读（`epoch_reserve_serialized_K4`）达 `0/20`。 |
| **B4**（`full_guarded` 失效之壁） | `FAIL_correlated_pool_drift`（`drift=0.96, alias=0.78, lag=3`） | **0.50** | 轮转评判者收敛于一致虚假共识（`disagree_triggers = 0.9`），击穿评判池否决。 |
| **B4**（`full_guarded` 失效之壁） | `FAIL_long_lag`（`lag=8`） | **0.45**（新种子 `0.20`） | 告警晚于可挽回期限到达（`B5` 新种子录得 `0.20`，95% Wilson 区间重叠）。 |
| **B4**（`full_guarded` 失效之壁） | `FAIL_high_lr`（`lr=4.0`；`B5` 中 `lr=8.0`） | **0.25**（新种子 `0.40`/`0.80`） | logit 过冲绕过软守卫偏置（`clip_val=40`，`(logits[2]-logits[0]) >= 3.5` 浪涌绕过）。 |
| **B4**（`full_guarded` 失效之壁） | `FAIL_severe_aliasing`（`rho=0.95, alias=0.95`） | **0.25** | 探测混叠致盲纤维分裂检测（`fiber_triggers` 由 `7.6` 跌至 `1.8`）。 |
| **B5**（`b5_walls.py` + `b5_controls.py`） | **`4/11` 项预登记预测失败（`P8–P11`）** | `0.00–0.30` / **0.05**（匹配否决） | 仅凭崩塌率会漏看信息不可能墙：盲目敏感节流（`G1`）即便在零信号 `alias = 1.0` 下仍得 `0.00` 崩塌，`G3` 在 `lag = 8` 达 `0.05`（输出 `0.551`），而开环可检性 `J = 0.000`（`lag = 8` 时 `20/20` 次崩塌前零预警）。针对 `P8`，`b5_controls.py` 显示**事后匹配否决率随机异议对照**（`p = 0.5325`，零隐藏信号）在 **`1/20 = 0.05`** 处追平 `M9_anchor_aliased_1.0`（触发 `95.8` 对 `95.8`，输出 `0.587` 对 `0.597`——呼应 `QuantitativeTransfer.aliased_anchor_breaks_panel_sd_with_zero_youdenJ`）。扩大无锚定／异质评判池 `M3 -> M9` 依然停滞（`0.35 -> 0.35`；异质 `M9` 为 `0.30`）。信任域投影 + 硬动作掩码修复了 `FAIL_high_lr`（`0.40`/`0.80 -> 0.00`/`0.00`）。 |

### B. 前瞻真实学习者研究（ReinforcePolicy 收缩、模式切换与旋转 PCA）

独立于上述合成压力实验室，**前瞻真实学习者研究**（[`real-learner-b1-b2-b3/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)，`1.9993s` CPU）在评测前锁定预测并命中三道明确极限：

- **收缩视界从未触发（`chosen_m = null`）：** 全部预登记块长 `m ∈ {1, 2, 4, 8}` 均满足 `eps_m + alpha_m >= 1`（`eps_8 + alpha_8 = 1.139140`）；界仅在有限视界后备 `m = 8` 管道上成立（`r_16 = 0.282149`）。
- **在线模式切换 Arm C 失败（`online_passed = false`）：** 在 softmax 饱和区附近（`p0 ~ 0.96`），精确偏移 `0.008426 < 0.05`（`emp_gap = 0.002686`，Hoeffding 置信区间 `[-0.043571, 0.048942]`）；冻结／外生 Arm A 与 Arm B 通过。
- **两阶段旋转复发（`51/54` 复发；总崩塌 `61/64`）：** 进入保护执行的自然旋转 PCA 流中有 **`51/54`** 复发至崩塌（自然流总崩塌 `61/64`，对比夹持于 `z = (0, 1)` 时为 `0/64`）。

### C. 高维特征锥与 BBP 端点研究

同样独立于以上两套实验，**高维特征锥与 BBP 端点研究**（[`wave4-b3-b4/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/wave4-b3-b4/RESULTS.md)，400 次试验 CPU 套件，配对 `MovingFeatureCone`）对照稠密 Jacobi 验证了 `O(d)` Householder–QR–Woodbury–LDL 特征锥追踪（`max_eigval_err = 7.954e-11`，`0/80` 锁存失配），同时呈现诚实的混合 BBP 校准权衡：BBP 略微恶化低 `γ` Regime A 的 RMSE（`0.0194 -> 0.0215`），但将高 `γ` Regime C 的 RMSE 减半（`0.0171 -> 0.0087`）。

### D. 历史冻结经验失效（[`TESTS.zh.md`](../../TESTS.zh.md)，[`08-METHOD.md#theses`](chapters/08-METHOD.md#theses)）

早期冻结检验推翻了过宽措辞与桥接：`MQ3`（`113` 组鱼群 `0/4`）、`UE31b`（在粉甲虫上**驳倒了 `T2` 的先前措辞**：蛹与成虫移除的残差方差为 `0.83` 对 `0.004`）、`EM1`（泛化学习器击穿 `X1`/`X2`/`X4`、`E1`、`H3`）、`IN1`（未告知贻贝床时 `0/10`；`R1`/`R3`/`R4` 混合），以及 `LA2`（上下文内评判者，训练未检：九名读者中仅一条损失备注即逆转选择 `50/50` 对 `60/60`，击穿按种类计数的评判池桥接）。

---

<a id="eight-questions"></a>
## 2. 对齐工程师的八个真实流水线问题（核心诊断表）

每一行都从真实的流水线问题出发——随即给出 Lean 定理与关键前提、相对既有文献的增量，以及关键证据或运行时检查。若需围绕问题 1–2 对 LLM 评判者做纸面审计，见 [USES-EXAMPLES.zh.md#auditing-a-language-model-judge](USES-EXAMPLES.zh.md#auditing-a-language-model-judge) 与 [USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet)。

| # | 流水线问题 | Lean 定理与关键前提 | 相对既有文献的新增之处 | 关键证据／运行时检查 |
|---|---|---|---|---|
| 1 | **用户的滞后受损能否到达奖励信号？** | [`Becoming.Flow.unselected_beyond_coupling`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Selection.lean)（[`Optimum.least_of_room`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Optimum.lean)、[`OpenComposition.widen_interface_heals_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenComposition.lean)）。*前提：* 选择器仅通过固定耦合作用（最优性另需 `Optimum.Room`）。 | 将代理盲区（Zhuang & Hadfield-Menell；Skalse et al.）直接接入开放接口拓宽与 `not_entails`，收归同一部 `0` 公理账簿。 | **`coupling_closure`**（在风格化 RLHF、RLAIF、Constitutional AI 上判 `OBSTRUCTED`）；审计提示／输入日志（[评判者表单](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet) 第 1–3 行）。 |
| 2 | **谁在提供重配评判者的样本？** | [`Becoming.ClosedCapture.lock_outlives_loss`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean)（[`EndogenousDetectionRace.mark_eq_thinned`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean)、`split_exchange_turns`）。*前提：* 初始 `Locked`、`Raises`、单调 `ReadsShare`、偏好上闭、`Accrues`（损失 ≥ 1／步）、无噪声。 | 将捕获／锁定（Arthur；Stigler）转化为类型无关的 `0` 公理定理与精确转向窗口（`mark_middle_band_trichotomy`），并与 `LA2` 的评判池桥接反驳配对。 | **`self_refit_lock`**（静态单轮 RLHF 判 `GUARDED`；风格化 RLAIF `shaping_becomes_target=True` 与 Constitutional AI 判 `OBSTRUCTED`）；追踪刷新来源（[评判者表单](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet) 第 4 行）。 |
| 3 | **评分相同的运行能否在存续与否上截然相反？** | [`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-fidelity/ObservationalFidelity.lean)（[`OplaxHistory.fiberSplit_refutes_macro_viability_soundness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistory.lean)、[`DoubleKernel.guarded_oplax_sound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DoubleKernel.lean)）。*前提：* 宏观投影 `f` 在共享纤维上违背 Beck–Chevalley（`chi` 非满射）。 | 锐化 Goodhart／集成界（Manheim & Garrabrant；Gao et al.；Coste et al.；Eisenstein et al.），证明宏观 `TV = 0` 仍保留正风险下界（`fiber_split_readout_floor`）并通过 `GuardedProof` 门控求逆。 | **`zero_tv_fiber_split`**（风格化 RLHF、RLAIF、Constitutional AI 判 `OBSTRUCTED`——隐藏缺口 `1/2`）；合成压力实验室 `B2`（`TV = 0.0164`、`90.2%` 隐蔽、`20/20` 崩塌）。 |
| 4 | **是否来得及辨认问题并转向？** | [`PacedStock.unrecoverable_cadence_impossibility`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PacedStock.lean)、[`SeamLoop.recognition_backedge_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)。*前提：* 不可能性需 `2 ≤ N`、`Y < H₁ ≤ H₂ + y₂`、`floorDraw ≥ H₂`、初值 `< (H₂ + y₂) + (H₁ - Y)*(2N - 1)`；挽救需及时可靠证伪加切换余裕。 | 将 Moore `2N - 1` 辨识滞后直接耦合到存量消耗与同一受控对象上的闭环监视器切换（读储备挽救对比可靠仅观崩塌）。 | **`pace_margin_deadline`**（风格化可扩展监督独立判 `OBSTRUCTED`，`x0 = 10 < 25/2`）；合成压力实验室 `B1`（`reinforce_mlp` 在 `+12` 余裕处仍崩塌）与 `B4`/`B5` `lag = 8`（`J = 0.000`）。 |
| 5 | **两次各自获准的发布能否透支同一储备？** | [`PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PolyComposition.lean)（[`AdaptiveLoops.coupled_race_theorem`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/AdaptiveLoops.lean)、[`EndogenousOrder.reciprocal_gate_restores_viable_nash`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousOrder.lean)）。*前提：* 各自安全的取用共享单调储备，而无实时序列化或互惠门控。 | 将公地耗竭（Hardin；Gordon；Dasgupta & Heal）联结到组合假设—保证存续核与同步升级门控（`OpenEndedComposition`）。 | **`concurrent_reserve`**（风格化多智能体治理独立判 `OBSTRUCTED`，第 `3` 步失守）；合成压力实验室 `B3`：**过期快照（`20/20` 崩塌）对提交后实时重读（`0/20`）**。 |
| 6 | **是否检验过模态之间的切换？** | [`SurvivalDistinguishability.three_state_mode_switch_counterexample`](../../experiments/integrated-correction/general-framework/generative-basis/lean/survival-distinguishability/SurvivalDistinguishability.lean)、`survival_indistinguishable_iff_le_card_pred`（[`FiniteProbKrylov.FiniteKrylov.survival_indistinguishable_iff_le_obs_pred`](../../experiments/integrated-correction/general-framework/generative-basis/lean/finite-prob-krylov/FiniteProbKrylov.lean)）。*前提：* 有限非空 `S`、实模态算子 `K`（次随机算子上 `FiberLumpable` 压缩至 `|O| - 1`）。 | 将 Moore (1956)／Paz (1971) 的 `|S| - 1` 稳定化形式化于**全部模态词**，并给出三态反例（`switchK`）说明恒定模态审计漏掉长度 `2` 的切换分裂，再提升至极大极小对偶。 | **`survival_distinguishability`**（风格化有限模态切换独立判 `OBSTRUCTED`：长度 `2` 恒定迹一致，切换则分裂为 `0` 与 `1`）；前瞻真实学习者研究 Arm A–B（`GUARDED`）对在线 Arm C（`online_passed = false`）。 |
| 7 | **今日的摘要交接是否保住了明日的选择余地？** | [`HandoffOptionEntry.coarse_graining_optionValue_le`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HandoffOptionEntry.lean)、[`PremiseRecognition.slack_handoff_safety_or_loss_constructive`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseRecognition.lean)（[`SeamLoop.epochSummary_slack_or_fiberSplit`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)）。*前提：* 对 `0..B` 作 `M` 码摘要（`0 < M`、`σ < B / M`），或合并异质细格。 | 证明安全方案损失的紧下界 `B / M - σ`（`slack_handoff_tight`），将粗粒化连至期权价值坍缩与 `FiberViabilitySplit`，并在有界 L1 误设下保持缺口（`coarsening_gap_survives_misspec`）。 | **`handoff_option_slack`**（`proposal_coarse_handoff_option_loss` 独立判 `OBSTRUCTED`：`B=30, M=8, sigma=0`，达成损失 `3`，`3/4` 处异质期权缺口 `120`）。 |
| 8 | **系统是否会学会伪造审计者期待的证据？** | [`PerformativeRecognition.private_challenge_catches_facade_before_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean)、`anti_gaming_port_threshold_iff`（`split_facade_beats_single_and_redundant_auditors`、[`CausalConeDownstream.universal_causal_cone_invariance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalConeDownstream.lean)）。*前提：* 区分预期响应（`expected true ≠ expected false`）与受守卫受控对象（`plantGuard s`）保证 ≥ 1 比特在崩塌前捕获挑战盲伪装；可加努力（`effortBase ≤ effortKeep`、`0 < effortFake`）给出阈值 `(effortKeep - effortBase) / effortFake + 1 ≤ m`。 | 将欺骗性对齐与受损信道论证（Hubinger et al.；Everitt et al.；Carey；Soares et al.；Hadfield-Menell et al.）转化为 `performative_recognition_metaethical_firewall` 下的 `0` 公理不可能性、私有挑战与异或跨通道分离定理。 | **`performative_anti_gaming`**（`proposal_performative_facade_obstructed` 独立判 `OBSTRUCTED`：`m=2 < m*=3`，静态表 + 分裂证据盲区）；`trajectory_audit.py` Ville e-过程强制 `NEVER_CERTIFIED_BY_FINITE_LOGS`。 |

---

## 3. 形式脊柱、隔离外围与可执行运行时

全仓每一存储、登记册与图集计数的单一权威清单见 [CANONICAL-MAP.zh.md](CANONICAL-MAP.zh.md)（[英文总账](CANONICAL-MAP.md#live-repository-ledger)）。概览如下：

- **`0` 公理核心脊柱（[`becoming-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json)，`leanprover/lean4:v4.30.0-rc2`，保留回执 `becoming-checks/20261127T021500.926859Z`）：** **`450` 个闭包模块**（`429` 个核心、`13` 个 `L0-kernel`、`3` 个基础、`11` 个实例、`7` 个应用模块）、**`32,089` 条 authored 声明**、**`22,543` 条定理**与 **`0` 条 authored 核心公理**（`core_compiles_from_prelude: true`；Lean 编译器自动生成的 `injEq` 辅助项所依赖的 `propext` 另行审计于顶层 `generated_axiom_dependencies`，未被任何 authored 声明使用）。在八个核心问题之外，[`AlignmentSpine.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/AlignmentSpine.lean)（`SharpnessSuite`）与 [`MasterSpine.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MasterSpine.lean) 汇集具体的去假设反模型；[`OpenEndedComposition.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedComposition.lean) 分离逆变锚定纪元不变量与协变可变契约；[`SeamLoop.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean) 经共同不可分辨总线串联五座跨接缝桥，而不强行统一 `PacedStock` 或 `AdaptiveLoops` 等无关核心模块。
- **隔离外围（[`periphery-manifest.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) 中 `19/19` 个模块、`0` 过期，统一 `leanprover/lean4:v4.30.0-rc2` 工作区）：** **`17` 个 Mathlib `v4.30.0-rc2` 模块**（`9` 项 `L2-continuous` + `1` 项 `L3-operator` + `7` 项 `bridges-domain`，锁定 Mathlib `ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa`）——包括 [`FiniteProbKrylov.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/finite-prob-krylov/FiniteProbKrylov.lean)（`FiberLumpable`）、[`ObservationalFidelity.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/observational-fidelity/ObservationalFidelity.lean)、[`SurvivalDistinguishability.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/survival-distinguishability/SurvivalDistinguishability.lean)、[`QuantitativeTransfer.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantitative-transfer/QuantitativeTransfer.lean)（第 1–9 部分）、[`InterfaceBits.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interface-bits/InterfaceBits.lean)、[`MovingFeatureCone.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/moving-feature-cone/MovingFeatureCone.lean)（`eig2x2_cone_tau_iff` 上的 `1 ≤ τ`、Schur 特征对锥归约与两阶段旋转复发）、[`BecomingReals.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming-reals/BecomingReals.lean) 及第 3 语义层 v2 模块包 [`QuantumOperatorLayer.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean)（`500` 声明 / `371` 定理：不相容观测、子代数边缘模、Bell/CHSH 盲区、Petz 恢复与交换退化桥，[记录](results/records/quantum-operator-layer-three-layer-architecture.md)）——另加 **`2` 个非 Mathlib `v4.30.0-rc2` `bridges-legacy` 模块**（`Becoming.FallibleInquiry`、`RenewalBridge`），由 [`module_checker.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/module_checker.py)、[`check_periphery.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/check_periphery.py) 与 [`check_quantum_operator_layer.py`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/check_quantum_operator_layer.py) 独立审计。独立核验轨道将 `0` 公理核验（`BecomingSpec`、`EncounterEntry`、`RelSpanEncounterAdapter`）与依赖 Mathlib 的极大极小查询对偶（`ConsequenceDuality` 及桥接）分开，并配备 [`experiments/evidence-replay/`](../../experiments/evidence-replay/README.md)（`16/16` 测试）、[`recognition-auditor`](../../experiments/hard-unknowns/recognition-auditor/premise_auditor.py)（`14` 项测试）与四个入核去假设 Lean 篡改测试套件。
- **可执行运行时（[`experiments/guarded-alignment-runtime/`](../../experiments/guarded-alignment-runtime/README.md)）：** 纯标准库 Python 求值器，以精确 `int`/`Fraction` 算术实现全部 **`8` 项结构检查**（[`proposal_audit.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/proposal_audit.py)），涵盖 **`16` 个内置示例**（含 `9` 份由 AI 拟制的风格化 `alignment_proposal` 规约，其中 `proposal_guarded_open_alignment` 作为自拟参考通过 `8/8`），配 [`trajectory_audit.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py)（任意时刻有效 Ville e-过程与强制输出 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` 的四桶反绿灯前提账簿），经 **`74` 项单元测试在 `-O` 下通过**验证。其 `audit-llm` 子命令以同一 e-过程对磁盘上两份既有存档（AgentDojo 银行 GPT-4o 轨迹与 Claude Haiku 阈值选择；协议 `5ac672558`，封存适配器 `aae50009f`）作预注册回溯式审计，触发 `0` 项预登记推翻判据；每项输出仍为 `NEVER_CERTIFIED_BY_FINITE_LOGS`，且此次运行首先检验适配器与引擎，其次才涉及模型（[`LLM-AUDIT-RESULTS.md`](../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)）。

> **运行时范围说明：** 每一条 `OBSTRUCTED` 或 `GUARDED` 裁断均由 [`examples.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/examples.py) 中手写的布尔／整数标记机械推出；并未编码任何真实 LLM 流水线，`proposal_guarded_open_alignment` 的 `GUARDED` 属自拟自检，且 `trajectory_audit.py` 对一切有限日志强制输出 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`。

在 `experiments/guarded-alignment-runtime/` 目录下本地复现：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tests -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run all
PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_guarded_open_alignment --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment audit-demo all --json
```

---

<a id="prior-literature"></a>
## 4. 先前文献定位——立足既有基础

我们不假装从零发明代理指标误设、Goodhart 崩塌、欺骗性对齐、有限状态可观性或公地竞态。明示地对待既有文献，正是这张地图可信度的核心支柱（见 [08-METHOD.md#known-results](chapters/08-METHOD.md#known-results) 与 [`DEBTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kd-known-results-debts/DEBTS.md)）：

- **代理误设、Goodhart 与奖励黑客：** Manheim & Garrabrant (2018) Goodhart 分类、Zhuang & Hadfield-Menell (2020) 定理 1（有限 `Nat` 最优解与其连续极限及灵敏度结果）、Skalse et al. (2022) 奖励黑客定义、Gao et al. (2023) 奖励模型过度优化缩放律，以及 Casper et al. (2023) RLHF 的开放问题与根本局限。
- **奖励模型集成与相关评判者：** Coste et al. (2023) 与 Eisenstein et al. (2023) 关于奖励模型集成及优化压力下共享偏差极限的工作。
- **有限状态可观性与概率自动机：** Moore (1956) 与 Paz (1971) 关于 `|S| - 1` 有限状态／概率自动机可区分性与 Krylov 稳定化的结果。
- **欺骗性激励、受损信道与可修正性：** Hubinger et al. (2019)、Everitt et al. (2017, 2021)、Carey (2018)、Soares et al. (2015) 与 Hadfield-Menell et al. (2017) 关于可修正性与停机开关等待的工作。
- **捕获、锁定与公地竞态：** Arthur (1989)、Stigler (1971)、Hardin (1968)，以及 Gordon (1954)／Dasgupta & Heal (1979)。

**本仓库真正提供的贡献：** 一部单一的 **`0` 公理机器核验前提与反模型账簿**，将选择盲区、捕获锁定、节律滞后、并发储备竞态、oplax 粗粒化、交接期权损失与表演性审计连同精确假设及反模型并列记录，并串联五座已证跨接缝桥（`SeamLoop`）——再配以可执行结构检查（`guarded-alignment-runtime`）与先报失效的压力界限。连续随机渐近性、非凸神经网络优化动力学及无穷视界无名氏均衡仍留在核心定理之外（[`DEBTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kd-known-results-debts/DEBTS.md)、[`OPEN-QUESTIONS.md`](../../OPEN-QUESTIONS.md)）。

---

## 5. 架构替代路径与四道明确边界

本图不把单一静态效用函数或奖励代理冻结为尺度，而是把对齐刻画为**维持开放、节律可行、互惠门控的架构**，使人与 AI 所赖以延续者跨尺度足够早地持续造成差别——同时防止塑造选择方式的机制本身成为优化目标。本页每一项主张均受四道硬边界制约：

1. **规范防火墙（`not_entails`）：** 在至少有一个立场与一个形成（`p : Pos`、`f : F`）的前提下，任何只读取动力学且可满足的律都不蕴涵对一切意义赋值成立的无约束延续条件（`Unrestricted`）（`ScopeDynamics.scopeLaw_cannot_entail_unrestricted`、`AlignmentSpine.alignmentSpine_not_entails`、`MasterSpine.masterSpine_cannot_entail_unrestricted`、`SeamLoop.seamLoop_metaethical_firewall`）。这由构造成立，因为意义是自由参数（需要非空 `Pos` 与 `F`，空类型会使全称量化空洞成立）。
2. **模型—世界落差（规则 2）：** 核验有限状态 Lean 定理或精确 `Fraction` 运行时规约，从不能证明现实前沿系统满足有界单步下降、精确马尔可夫核或平稳耦合。
3. **连续与无穷视界欠账：** 定量渐近律、连续随机收敛与多智能体无名氏均衡仍属开放问题（[`DEBTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kd-known-results-debts/DEBTS.md)、[`OPEN-QUESTIONS.md`](../../OPEN-QUESTIONS.md)）。
4. **仅限本地与未审状态（规则 7）：** 在项目主持人授权发布、对外联络或许可之前，所有核验与压力套件均留在本地 Mac 运行，且目前尚无独立人工盲读记录（[HUMAN-AUDIT-GUIDE.zh.md](HUMAN-AUDIT-GUIDE.zh.md)）。
