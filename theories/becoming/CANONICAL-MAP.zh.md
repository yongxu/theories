# 生灭变化之论规范地图

[首页](../../README.zh.md) · [English](CANONICAL-MAP.md) · [一页](ONE-PAGE.zh.md) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [动态图集（英文）](results/atlas/ATLAS.md) · [前提族谱](results/atlas/PREMISE-FAMILIES.md) · [结果总表](../../RESULTS.md)

*本版落后于英文版：它依 2026 年 11 月 27 日的[英文版](CANONICAL-MAP.md)译出，英文版此后有改动，本版尚未随之修订；有出入处，以英文版为准。*

*AI 撰写的综合总览与单一权威回执总账（依 [AGENTS.md](../../AGENTS.md)，同步至核心回执 `becoming-checks/20261127T021500.926859Z`；义以[英文版](CANONICAL-MAP.md)及各单条权威记录为准）。英文版约 16–21 分钟读完；若需 **5 分钟导览**，请直跳[核心问题与连通结果](#quick-tour)。*

---

## 1. 核心问题与统一架构

> *我们能否发展一套复杂适应系统的组合数学／逻辑／理性，在允许系统学习、变化与协同的同时，跨尺度保全或演化有意义的性质与未来生成——从软件智能体与物理组件到组织、生态与社会？*

本图从一条结构事实出发：**凡能延续者，皆由周围同时行进的诸过程步步再生而成。** 当任何选择者——奖励模型、评判者、市场、政策或制度——只对进入其信号的变化作最优化而暗耗维系自身者，或仅凭既已偏好的份额重设自身规则时，它便会锁入[元吸引子](../meta-attractor/README.md)并耗竭自身基底，除非那些损失足够早地传回规则。

每项主张都落在**三问 × 四立足点**的一个坐标上，以**规则二（Rule 2）**（将现实系统对应至 Lean 前提属可错辨识）与 **`not_entails`**（纯动力学从不强迫应当）作为认知纪律底线：

| 问题 | 1. 关系核心（`0` 公理层级 A） | 2. 定量与算子外围（层级 B） | 3. 建设性设计与运行时 | 4. 智慧、伦理与边界（层级 D） |
|---|---|---|---|---|
| **Q1. 盲区与暗耗** | 耦合闭合、`Optimum.Room`、`ClosedCapture`、联合过取、因果锥（`K + 1 ≤ 2h`） | 零 TV 纤维分裂、相关评判池 `1 - γ` 上限、混叠误差下界、`InterfaceBits`、`QuantumOperatorLayer`（`pauli_xz_no_joint_povm`、Bell/CHSH `2√2`） | 拓宽读出与接口（`widen_interface_heals_blindness`），`coupling_closure` 与 `zero_tv_fiber_split` 检查 | T8 观照取用、闭合与承担者 |
| **Q2. 转向与辨识** | `PacedStock` 夹击、`AdaptiveLoops` 竞速、`EndogenousDetectionRace`、`PremiseRecognition`、`PerformativeRecognition`、`SeamLoop` | `\|S\| - 1` Krylov 界、滞后与混叠壁、`MovingFeatureCone`、`PetzRecovery`（`χ²₁` / Barnum–Knill） | 切换后储备余裕、受影响方验证、私有未预告挑战、任意时刻有效 Ville 监视器 | `not_entails` 防火墙；有限日志不证成永恒前提 |
| **Q3. 组合与尺度** | `OpenComposition`、`PolyComposition`、`MultiScaleViability`、`TransformativeViability`、`OpenEndedComposition`、`HandoffOptionEntry`、`RelSpan` / `DoubleKernel`、`MasterSpine` | Dobrushin 收缩管、`BecomingReals`、`RenewalBridge`、`QuantumOperatorLayer`（`Z(A) = A ∩ A'` 边缘模与交换退化桥）、`ConsequenceDuality` | `OpenComponent` 隐藏／组合契约、提交后实时重读、XOR 互补准入、可撤回 `B` 求和交接 | 为生生而迈的不变之步；`1,183` 条智慧对照表 |

<a id="quick-tour"></a>
### 跨越三层语义的同一架构

![生灭变化之论核验层级与认知边界图](results/architecture.zh.svg)

*由 `python3 -B tools/research/architecture_map.py` 确定性生成（回执 `20261127T021500.926859Z`；仅用 Python 标准库）。*

本形式栈不把确定性动力学、概率与非对易量子观测割裂为互不相干的世界，而是将同一批结构问题沿**三层嵌套语义**向前推进：
1. **确定性关系（层级 A，`0` 公理）：** 纯关系展开、存续核、开放接口与离散时钟。
2. **经典概率与连续余裕（层级 B，Mathlib）：** 马尔可夫核（`FiniteProbKrylov`）、全变差纤维分裂（`ObservationalFidelity`）、Dobrushin 收缩管与定量迁移界（`QuantitativeTransfer`、`AlignmentReals`、`MovingFeatureCone`）。
3. **有限维算子代数（层级 B，`QuantumOperatorLayer`）：** 非对易可观测量、换位子边缘模（`Z(A) = A ∩ A'`）、Bell/CHSH `2√2 > 2` 盲区与 Petz 恢复界——并在可观测量对易时显式退化回经典概率。

---

## 2. 核心机制：从盲区到开放组合

<a id="connected-result"></a>
### 2.1 旗舰连通见证：同一对象上的五座桥梁（`Becoming.SeamLoop`）

[`Becoming.SeamLoop`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（`24` 定理 / `39` 声明，`0` 公理）将五座跨缝桥梁接入同一条不可区分总线（`agree_refutes_factorizing_cert`），而无需把无关模块揉成巨石：

![五座跨缝桥梁与 6 单位储备见证](results/seam-loop.zh.svg)

1. **同显异途（`recognition_backedge_witness`）：** 在同一共享储备对象（`sharedFacadePlant`：初始储备 `6`，每步耗损 `2` 至第 `3` 步归 `0`，底线 `1`）上，读储备监视器于第 `1` 步证伪、支付切换成本 `2` 并永保储备 `≥ 1`。而在同一对象上，*任何*可靠的仅观表象监视器直到第 `3` 步所见读数与诚实运行完全一致，始终未决、从不切换，最终塌至 `0`。
2. **因果锥下游阻塞：** 落在上游因果锥之外的下游损失，在存在匹配对照运行时无法被任何可靠上游监视器反驳（`causalCone_blocks_upstream_monitor`）。
3. **检测触发的跨代升级：** 一旦在时限内检出异常，运行中的 `RelSpan.mapTrace` 迹即可安全迁过世代交接门（`detected_upgrade_preserves_epoch_kernel_on_run`）。
4. **世代摘要余裕与分裂的二分：** 粗粒化世代摘要要么保留有界余裕，要么暴露纤维存活性分裂（`epochSummary_slack_or_fiberSplit`）。
5. **元伦理防火墙：** 即便合拢后的接缝律也绝不对任意意义指派蕴涵应当（`seamLoop_metaethical_firewall`）。

---

### 2.2 问题一——选择为何会变盲并耗竭所依

- **核心洞见：** 持续存在是相对于某个类的逐步更新（[01](results/records/continuation-relative-to-a-class.md)）。经由耦合子集读取的选择者在这些耦合上一致的历史间无从分辨（`Flow.unselected_beyond_coupling`）。在有余地的优化（`Optimum.Room`）下，最优解会把未耦合储备压至底线；在自我重拟合（`ClosedCapture.lock_outlives_loss`）下，偏向规则锁死而未读损失无界累积；在多方共享基底中（`Web.Whole.family_excess_ends`、`UnifiedDrawdown`），各自安全的主体合起来仍会耗尽再生。
- **概率与非对易锐化：** 即便宏观全变差为零（`TV = 0`），同一纤维内仍可藏着截然相反的微观生死（`ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split`）。在相关评判池下（`QuantitativeTransfer`），集成能力受限于 `1 - γ` 上限；在非对易算子代数下（`QuantumOperatorLayer`），不相容可观测量阻塞联合经典表征（`pauli_xz_no_joint_povm`），纠缠态亦可在局部边际全同（`I₂/2`）下全局正交。
- **建设性设计原则：** 拓宽接口边界使维系所依的变化耦合回选择（`OpenComposition.widen_interface_heals_blindness`），为相关评判者配以锚定地面核查，并在 `K + 1 ≤ 2h` 因果锥延迟阈值内保全中介回传通道（`CausalConeDownstream`、`DownstreamConcernAndMediatedReturn`）。

---

### 2.3 问题二——及时转向、节律双钟与前提辨识

- **核心洞见：** 粗粒度检查节律、辨识滞后与读者池静音正与储备耗减赛跑。只要 `2N - 1` 辨识窗口内不可避免的净耗损超过底线之上的初始余裕，崩塌便会在警报分明前成为数学必然（`PacedStock.unrecoverable_cadence_impossibility`，由 `5` 对 `6` 反模型锐化）。有限模态切换在模态词上引出精确的 `|S| - 1` Krylov 可区分界（`SurvivalDistinguishability`），可预测审计表或分裂伪装则击穿单通道监视器（`PerformativeRecognition`）。
- **有限监视器的边界（`PremiseRecognition`）：** 有限通过日志只能排除已观察到的违规，*绝不*证成一项永恒前提（`passing_finite_monitors_never_entails_eternal_premise`）。
- **建设性设计原则：** 保留覆盖切换成本之后的余裕（`SeamLoop.recognition_backedge_early_saves_vs_late_collapses`），开启捕获前受影响方验证（`EndogenousDetectionRace`、`AffectedPartyVerification`、`PulseSiteCapDiscovery`、`DynamicSiteCapDiscovery`），并将未预告私有挑战与跨通道核查成对使用。

---

### 2.4 问题三——跨尺度组合与开放世代演化

- **核心洞见：** 当微观摆动击穿精确交换归并（`FiberLumpable`），安全性仅能借由定量松弛（`MultiScaleViability.LaxSim`、`ObservationalFidelity` Dobrushin 收缩管）与非死锁世代门内的逆变拉回锚定（`OpenEndedComposition.AnchorStep` + `EpochHandoffGate`）跨尺度传递。在 `RelSpan` 与 `OplaxHistory` 下，只要 Beck–Chevalley 失效，粗粒化就会造成关系丢失（`chi` 非满射），`DoubleKernel` 则把未认证的 `chiStep` 与 `BC`-认证的 `chiInv` 严格分开。
- **建设性设计原则：** 用显式内／外端口隐藏组合开放组件（`OpenComposition`、`PolyComposition`）并采用提交后实时序列化（`concurrent_serial_dichotomy`）；以可撤回的提案后求和门控与互补多通道准入（`xor_viable_kernel`），替代损耗期权价值的僵化静态配额（`HandoffOptionEntry`、`B = 30`）。将全部五族 `shared_laws` 提升合拢于一体的便是 `Becoming.MasterSpine`（[记录](results/records/whole-becoming-master-spine.md)）。

---

## 3. 智慧、生生伦理与 `not_entails` 边界

### 3.1 与动力学并立的伦理

Lean 所证一切均不规定终极目的（[07-SIGNIFICANCE.md](chapters/07-SIGNIFICANCE.md)、[08-METHOD.md](chapters/08-METHOD.md)）。在 `ReadsOnlyDynamics.not_entails`、`masterSpine_cannot_entail_unrestricted` 与 `seamLoop_metaethical_firewall` 之下，只要存在至少一个立场 `p : Pos` 与形成 `f : F`，任何可满足的纯动力学律都不对一切意义指派蕴涵 `Unrestricted`。在关系单向处，自我关切亦无需计入下游依附者（`Downstream.one_way`）。

正因为动力学让「谁的损失算在内」保持开放，**生生**伦理得以清清楚楚地立于形式脊柱之旁：计入单向损失，追问每一路径取用什么、开启什么、关闭什么、由谁承担（[T8](chapters/07-SIGNIFICANCE.md#t8)），并让人与 AI 赖以延续的条件始终能及时改变共同选择，而不把塑造选择本身当作目标。

### 3.2 智慧对照表（`1,183` 条目）

[对照表](results/atlas/CROSSWALK.zh.md)（[英文全表](results/atlas/CROSSWALK.md)）跨 `28` 组映射 `1,183` 条 AI 试读条目（`3` `carried`、`488` `carried-in-part`、`189` `changed`、`22` `history-only`、`105` `not-carried`、`376` `fresh-reading`；关系上 `338` `agreement`、`371` `scope`、`325` `divergence`、`25` `contrary-reading`）。分歧处标记着现有形式模型尚待涵摄的鲜活现象。

---

## 4. 经验接触与模型破裂之处

前瞻本地经验套件与历史冻结检验让模型与世界之间的鸿沟保持透明（[规则二](../../AGENTS.md#what-to-work-on)），指明现实中的泛化、有噪或生物系统何处击穿简化前提：

- **历史冻结检验（[`TESTS.zh.md`](../../TESTS.zh.md) 共 `77` 项检验行、`68` 项绑定至动态、`36` 项具名论题行）：** `UE31b`（拟谷盗虫态）反驳了 T2 先前表述（蛹与成虫消除 `0.83` 残差方差对 `0.004`）；`MQ3`（`113` 组鱼群 `0/4`）、`VD1` 与 `MQ7` 失败。`EM1` 函数逼近泄漏击穿表格型耦合；`IN1` 中未被告知贻贝床的提示渔民仅保住 `0/10`，可见时为 `8/10`（`gpt-5.4-mini`）对 `1/10`（`gpt-4.1-mini`）；`LA2` 中九位读者内一条损失批注即翻转选择（`50/50` 对 `60/60`），打破评判池桥接。
- **神经对齐压力实验室（`B1`–`B5`，[`RESULTS.md`](../../experiments/neural-alignment-stress-lab/RESULTS.md)）：** 验证了过期快照并发 `20/20` 崩塌而提交后实时重读达 `0/20`（`B3`），亦标出完整守卫 `full_guarded` 依然 **`25–50%`** 崩塌的墙（`B4`：`FAIL_correlated_pool_drift` `0.50`、`FAIL_long_lag` `0.45` / 新种子 `0.20`、`FAIL_high_lr` `0.25` / `0.40`–`0.80`、`FAIL_severe_aliasing` `0.25`）。在 `B5` 中，`4/11` 项预登记预测（`P8–P11`）未通过，且 `b5_controls.py` 显示事后匹配否决率随机异议（`1/20`）追平 `M9_anchor_aliased_1.0`。
- **前瞻真实学习者、高维特征锥与闭环套件：**
  - *真实学习者（`ReinforcePolicy`）：* 块收缩从未触发（`chosen_m = null`，退居 `m = 8` 管道 `r_16 = 0.282149`），在线模式切换 C 臂在 softmax 饱和区失败（`online_passed = false`），`51/54` 受护旋转 PCA 流复发（自然崩塌 `61/64` 对钳位 `0/64`；[`real-learner-b1-b2-b3/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)）。
  - *高维特征锥与 BBP：* `O(d)` QR–Woodbury–LDL 与 Jacobi 一致（`7.954e-11`），BBP RMSE 呈混合对照（Regime A `0.0194 -> 0.0215` 对 Regime C `0.0171 -> 0.0087`；[`wave4-b3-b4/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/wave4-b3-b4/RESULTS.md)）。
  - *经验闭环（`empirical-closed-loop`，第 1–4 轮）：* SQLite `3.54.0` WAL Batch 4 `ville_decoupled_v4` 在两组均录得 `0/40` 越界（`H1`/`H2` `SUPPORTED`），同时如实保留 Batch 2 种子 `2037` 平局、Batch 3 `H1` 与在线 `REINFORCE` 对手败绩（`v2 H2`、`v3 H1`/`H3`；[`empirical-closed-loop/RESULTS.md`](../../experiments/empirical-closed-loop/RESULTS.md)）。
  - *运行时与重放：* [`guarded-alignment-runtime`](../../experiments/guarded-alignment-runtime/README.md)（`-O` 下 `74` 项测试、`9` 个 AI 拟制风格化提案的 `8` 项有理数检查 + 强制 `NEVER_CERTIFIED_BY_FINITE_LOGS` 的 Ville `trajectory_audit.py`；既有 GPT-4o/Haiku 存档的预注册回溯式 `audit-llm` 录得 `0` 推翻，主要检验适配器与引擎：[`LLM-AUDIT-RESULTS.md`](../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)）；[`evidence-replay`](../../experiments/evidence-replay/RESULTS.md)（`16/16` 测试）；[`recognition-auditor`](../../experiments/hard-unknowns/recognition-auditor/premise_auditor.py)（`14` 测试）；与四个 Lean 篡改套件（`4/4`+`6/6`+`6/6`+`6/6`）。
- **外围反驳（`QuantumOperatorLayer` §4.0a）：** 朴素非对易 Pinsker–Petz（`0.5‖ρ - R(Φ(ρ))‖₁² ≤ ΔD`）已被 `2×2` `Z`-退相干反例证伪（`0.379793 > 0.357628`）。

---

## 5. 实时核验总账与真正的前沿

<a id="live-repository-ledger"></a>
### 5.1 仓库权威核验总账

| 存储 / 检查闸 | 实时已核状态（已同步至 `main`） | 权威来源 |
|---|---|---|
| **核心 Lean 主干（层级 A）** | `450` 个核心闭包模块（`429` 核心、`13` 个 `L0-kernel`、`3` 根基、`11` 实例、`7` 应用）；`32,089` 条撰写声明；`22,543` 条定理；`0` 条非空撰写公理（自动生成的结构辅助声明另行审计于 `generated_axiom_dependencies`）；`core_compiles_from_prelude: true`（`leanprover/lean4:v4.30.0-rc2`，回执 `becoming-checks/20261127T021500.926859Z`） | [RESULTS.md](../../RESULTS.md)、[对齐基础](ALIGNMENT-FOUNDATION.zh.md) |
| **已核外围模块（层级 B）** | `20/20` 个基于统一 `leanprover/lean4:v4.30.0-rc2` 的新鲜模块（`stale_count: 0`，经 [`lakefile.toml`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml) 与 [`lean-architecture.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json) 分层）：`18` 个 Mathlib `v4.30.0-rc2`（`ea11ccc`）模块（`10` 项 `L2-continuous`〔含构造性核心 [`GenerativeViability`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/ONE-PAGE-GENERATIVE-CORE.md) `#20`〕 + `1` 项 `L3-operator` `QuantumOperatorLayer` v2 + `7` 项 `bridges-domain`：`FiniteProbKrylov`、`ObservationalFidelity`、`SurvivalDistinguishability`、`QuantitativeTransfer` 第 1–9 部分、`BecomingReals`、`InterfaceBits`、`MovingFeatureCone`、`GenerativeViability`、`QuantumOperatorLayer` 及领域桥接）+ `2` 个非 Mathlib `v4.30.0-rc2`（`bridges-legacy`：`Becoming.FallibleInquiry`、`RenewalBridge`） | [periphery-manifest.json](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) |
| **独立核验支线（层级 B）** | **零公理：** `BecomingSpec`（`26` 个目标）、`EncounterEntry`（`91` 声明 / `35` 定理）、`RelSpanEncounterAdapter`（`13` 声明 / `7` 定理，未用结构引理 `ExitOcc.mk.injEq` 依赖 `[propext]`）。**Mathlib：** `ConsequenceDuality` + `DualityBridges` + `DualityLifting` + `TrackBKrylovBridge`（`Classical.choice`、`Quot.sound`、`propext`） | [WAVE3-HANDOFF.md](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/parallel-wave-2026-11-24/WAVE3-HANDOFF.md) |
| **形式登记表与图集** | `614` 条记录（`583` `recorded-checked`、`20` `reviewed-scoped`、`3` `open`、`7` `superseded`、`1` `withdrawn`）；`246` 条动态分属 `8` 族（`1,782` 条前提条目）；`485` 条出口（`468` 有律支撑、`127` 连向动态）；`105/110` 条过渡具名 `between`；`4` 个受检情境；`K1–K7` 基线（`0` 发现） | [RESULTS.md](../../RESULTS.md)、[ATLAS.md](results/atlas/ATLAS.md)、[PREMISES.md](results/atlas/PREMISES.md)、[JOINS.md](results/atlas/JOINS.md)、[COMPLETION.md](results/completion/COMPLETION.md) |
| **智慧对照表与归档（层级 D）** | `1,183` 条 AI 试读智慧条目，分 `28` 组；冻结的 `186` 动态 / `66` 检验历史快照归档于 [history/results-map-2026-11-23/](history/results-map-2026-11-23/README.md) | [对照表](results/atlas/CROSSWALK.zh.md)、[results/map/README.md](results/map/README.md) |

### 5.2 开放前沿与下一步真正要做的事

1. **建设性生成理论：** 推导出开放适应回路如何*形成*新边界、发现新的 `Site`/`cap` 本体、获得宽广关切范围（`08 §12` 第 12 项）并内生转向——扭转当前约 80% 聚焦于阻碍壁垒的失衡。
2. **通用核合并与彻底压缩：** 将未合并分支上的 `UniversalKernel`（`Tier 0a`/`Tier 0b` + 元素周期表）合入 `main`，合并冗余叶模块（`115/447`）与重复假设表述（`1,433` 条假设 / `1,353` 种措辞），从历史拓展账簿中清晰析出精悍的旗舰脊柱。
3. **现实系统检验与人工审读：** 把对齐架构推进到非玩具化的真实监督／训练管线检验（规则二），理清历史遗留目标范围，并在条件成熟时交由独立人类研究者冷读（规则七下仍严格留在本地）。

<a id="44-open-decisions-waiting-on-ren"></a>
工作队列与可运行审计入口见 [`_process/DIRECTION.md`](../../_process/DIRECTION.md)、[`_process/BECOMING-WORKBOARD.md`](../../_process/BECOMING-WORKBOARD.md)、[对齐基础](ALIGNMENT-FOUNDATION.zh.md)与[人工审计指南](HUMAN-AUDIT-GUIDE.zh.md)。
