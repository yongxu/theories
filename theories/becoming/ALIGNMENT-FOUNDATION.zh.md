# 组合式 AI 对齐：结构架构与诊断文法

[English](ALIGNMENT-FOUNDATION.md) · [首页](../../README.zh.md) · **对齐基础** · [人工审计指南](HUMAN-AUDIT-GUIDE.zh.md) · [规范地图](CANONICAL-MAP.zh.md) · [一页](ONE-PAGE.zh.md) · [成果登记（英文）](../../RESULTS.md) · [检验](../../TESTS.zh.md) · [审查包](review/README.zh.md)

*诊断表约需八分钟读完。可按[一小时审计指南](HUMAN-AUDIT-GUIDE.zh.md)运行各项核验，也可在[核验总账](CANONICAL-MAP.zh.md)查阅已有结果。*

**核心对齐论题。** 这条技术脊柱是更广阔的**「测绘道理／wisdom」**公共地图面向 AI 对齐的一面——把如同素数一样本来就在那里的延续、盲区、暗耗、锁死与组合不变量形式化出来，让人、各学科与 AI 拥有共同可核验的地面（[AGENTS.md](../../AGENTS.md)）。只要优化经由有界耦合作用（`Selection.unselected_beyond_coupling`）、规则仅按已经偏好的份额自我重设（`ClosedCapture`）、响应滞后于储备耗减（`PacedStock`）、共享未序列化的基底（`PolyComposition`）或依赖可预测／分裂的证据（`PerformativeRecognition`），固定价值、单一奖励代理与被动评测便会在结构上必然失效。本框架不追逐单一静态效用函数，而是将对齐刻画为**维持开放、节律可行、互惠门控的架构**，使人与 AI 所赖以延续者跨尺度足够早地持续造成差别——同时不让塑造选择本身成为优化目标。

> **认知纪律（我们的底线，而非完备性宣称）：** 我们不宣称拥有「唯一对齐方案（`"THE alignment"`）」。形式定理相对于明示模型前提成立；把现实中的训练运行或制度对应到前提上始终是可错辨识（[规则 2](../../AGENTS.md#what-to-work-on)）；纯动力学从不推出价值（在存在 `p : Pos`、`f : F` 下 `not_entails`）；有限通过日志也永不证成永恒安全。

---

<a id="eight-questions"></a>
## 1. 对齐工程师面对的八个真实流水线问题（核心诊断表）

每一行都从真实的流水线失效通道出发——给出已证 Lean 机制与关键前提、相对既有文献的新增之处，以及关键证据或运行时检查。若需围绕问题 1–2 对 LLM 评判者做纸面审计，见 [USES-EXAMPLES.zh.md#auditing-a-language-model-judge](USES-EXAMPLES.zh.md#auditing-a-language-model-judge) 与 [USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet](USES-EXAMPLES.zh.md#the-judge-audit-as-a-sheet)。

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

## 2. 架构替代路径、形式脊柱与可执行运行时

### 2.1 建设性设计原则

本图不试图冻结单一目标指标，而提炼出六项维持适应性监督存活的已核结构要求：
1. **开放接口与边界拓宽（`OpenComposition`、`SeamLoop`）：** 暴露维系基底与受影响方反馈通道，而不把评判者关在有损摘要之后。
2. **切换后储备余裕（`PacedStock`、`SeamLoop`）：** 确保 `2N - 1` 辨识延迟加切换成本不超过剩余储备余地。
3. **提交后实时序列化（`PolyComposition`、`B3`）：** 要求并发更新者在提交后实时重读基底，而非依赖过期快照。
4. **互补多通道证人（`HandoffOptionEntry`、`PerformativeRecognition`）：** 在单通道筛选致盲处配对独立／异或通道与未预告私有挑战。
5. **可撤回交接（`HandoffOptionEntry`、`OpenEndedComposition`）：** 用可撤回的提案后核查及跨世代 `AnchorStep` 逆变拉回取代僵化静态配额。
6. **任意时刻有效证伪（`PremiseRecognition`、`trajectory_audit.py`）：** 把有限监控当作带显式余裕的反驳机制，而非证明（`NEVER_CERTIFIED_BY_FINITE_LOGS`）。

### 2.2 机器核验脊柱、隔离外围与运行时

全仓每一存储、登记册与图集计数的单一权威清单见 [CANONICAL-MAP.zh.md](CANONICAL-MAP.zh.md)（[英文总账](CANONICAL-MAP.md#live-repository-ledger)）。概览如下：

- **`0` 公理核心脊柱（[`becoming-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/becoming-verification.json)，`leanprover/lean4:v4.30.0-rc2`，保留回执 `20261128T235219.484476Z`）：** **`474` 个闭包模块**（`453` 核心、`16` `L0-kernel` 锚定 `Becoming.Kernel.{Modal,DissipativeOpen,Enriched,Diagonal,FiniteCounting}`、`3` 基础、`11` 实例、`7` 应用）、**`32,560` 条 authored 声明**、**`22,829` 条定理**与 **`0` 条 authored 核心公理**（`core_compiles_from_prelude: true`）。`Becoming.Kernel.*` 与 `Becoming.Frame` 承载 `Core Kernel I`（[`KERNEL.zh.md`](KERNEL.zh.md)），[`EvaluativeIndependence.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EvaluativeIndependence.lean) 与 [`EvaluativeBridge.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EvaluativeBridge.lean) 将 `not_entails` 推广为跨确定性、随机、非短视、社会聚合与语境依赖评估器的通用参数独立性定理（[记录](results/records/evaluative-independence-universal.md)），[`AlignmentSpine.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/AlignmentSpine.lean)（`SharpnessSuite`）与 [`MasterSpine.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/MasterSpine.lean) 汇集去假设反模型，[`SeamLoop.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean) 串联五座跨接缝桥。
- **隔离外围与分层扩展（[`periphery-manifest.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json) 中 `26/26` 个模块、`0` 过期，统一 `leanprover/lean4:v4.30.0-rc2` 工作区）：** **`24` 个 Mathlib `v4.30.0-rc2` 模块**（`2` 项 `L0-universal` + `5` 项 `L1-L3-constructive` + `9` 项 `L2-continuous` + `1` 项 `L3-operator` + `7` 项 `bridges-domain`）——领衔模块为 **Core Kernel II** [`OperationalSpace.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace.lean)（`#24`：基范数 DPI、四条无矩阵 Tier `+1` 经典性谓词、Donsker–Varadhan `θ ∈ (0, ∞]`、Willems 循环小增益、可交换族的广播构造与一对满秩非交换态的广播障碍、`L2`/`L3` 姊妹模型与五合一周期表）、向下归约后的 [`UniversalKernel.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel.lean)（`#20`）、含 Donsker–Varadhan 桥及认知流/爱场的 [`GenerativeViability.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability.lean)（`#21`）、[`ScaleIrreducibility.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility.lean)（`#22`）、开放本体与尺度凝聚包 [`OpenOntology.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/open-ontology/OpenOntology.lean)（`#23`：`6` 文件、`176` 定理 / `339` 声明，含 `113` 条 `L1` `0` authored 公理定理；[记录](results/records/open-ontology-and-scale-condensation.md)）、七大构造支柱 [`ConstructiveSynthesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis.lean)（`#25`：局部观测策略合成、APS 无监护自生、零公理反射捕获与开放未来 `AG EF`、Ville 任意时刻超鞅、离散亚稳态、Wald–Chernoff 主动探测与非平稳 SGD 追踪）及开放本体关切涌现包 [`ConcernEmergence.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/concern-emergence/ConcernEmergence.lean)（`#26`：`7` 文件、`179` 定理 / `390` 声明 / `1,645` 环境常量，含 `72` 条 `L1` `0` authored 公理定理、`L2` 零项目 `L3` 引入、原生 `L3` `QuantumConcernStage`、零自由旁参 `CoupledThreeLayerCoreLaw` 与四维防火墙；[记录](results/records/concern-emergence-and-open-ontology-phases.md)），并列 `FiniteProbKrylov`、`ObservationalFidelity`、`SurvivalDistinguishability`、`QuantitativeTransfer`、`InterfaceBits`、`MovingFeatureCone`、`BecomingReals` 及 [`QuantumOperatorLayer.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer.lean)（`#19`）——另加 **`2` 个非 Mathlib `bridges-legacy` 模块**（`Becoming.FallibleInquiry`、`RenewalBridge`），配合全套 `-O` 篡改测试套件核验（含 `test_open_ontology_tampers.py` 与 `test_concern_emergence_tampers.py`）。
- **可执行运行时（[`experiments/guarded-alignment-runtime/`](../../experiments/guarded-alignment-runtime/README.md) 与统一 [`tools/daoli.py`](../../tools/daoli.py)）：** 纯标准库 Python 求值器，以精确 `int`/`Fraction` 算术实现全部 **`8` 项结构检查**与 **`6` 槽结构化案例诊断**（含 `--verify-lean` 实回执核对），涵盖 **`16` 个内置示例**（含 `9` 份风格化 `alignment_proposal` 规约），配 [`trajectory_audit.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py)（Ville e-过程强制输出 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`），经 **`83` 项单元测试在 `-O` 下通过**验证。其 `audit-llm` 对既有 GPT-4o 与 Haiku 存档作预注册回溯式审计，触发 `0` 推翻（[`LLM-AUDIT-RESULTS.md`](../../experiments/guarded-alignment-runtime/LLM-AUDIT-RESULTS.md)）。

> **运行时范围说明：** 每一条 `OBSTRUCTED` 或 `GUARDED` 裁断均由 [`examples.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/examples.py) 中手写的布尔／整数标记机械推出；并未编码真实 LLM 流水线，`proposal_guarded_open_alignment` 的 `GUARDED` 属自拟自检，且 `trajectory_audit.py` 对一切有限日志强制输出 `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`。

在 `experiments/guarded-alignment-runtime/` 目录下本地复现：

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s tests -v
PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run all
PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment run proposal_guarded_open_alignment --json
PYTHONDONTWRITEBYTECODE=1 python3 -B -m guarded_alignment audit-demo all --json
```

---

## 3. 压力测试、证伪与四道硬边界

**什么信息赶上了最后一次派送？** 在案例 91004 中，已训练的调度器原本选了 A，接收端也已发布 A 的收件回执。一次运行中，发送端在最后一单定案前查询回执，改发给 B，两位客户都收到了。配对运行中，发送端把最后一单定给 A 后才查询回执，B 因而没有收到。在 96 个可及时查询回执的生成负载中，按客户身份对应回执，兑现了 192 项承诺中的 168 项。查询和派送次数相同，打乱身份对应后只兑现了 143 项。若配对比较未显示相对打乱身份的显著增益，或误拦次数更多，预先登记的主张即告失败。对这个调度器，只需服务尚无收件确认的客户，两位都已确认时就停发。两位都未确认时沿用原调度器的选择，这条规则在全部九种可能的输入上都与按身份核对的规则和校准过的阈值规则作出相同决定。[试验方案](../../experiments/real-pipeline-audit/learned-receiver/PROTOCOL.md) · [案例、配对结果与穷举核验](../../experiments/real-pipeline-audit/learned-receiver/RESULTS.md) · [复算记录](../../experiments/real-pipeline-audit/learned-receiver/score.py)

在一条实测加热器轨迹上，根据预测余量选择测温时机，多报了四次警。固定在每段中点测温误报 67 次，按余量测温误报 71 次。两种做法都只读了 19 次传感器，也都检出了全部 106 个阳性预测目标。[加热器试验与复算](../../experiments/limited-sensor-oversight/README.md)

在另两次实测运行中，每次都限查 18 次。只看最近十个周期的温度趋势，就能在第一次找出全部七个符合条件的时段，在第二次找出全部六个。加入当前加热指令取得了相同结果；在这两条记录上，仅看温度趋势已经足够。[两次实测比较](../../experiments/limited-sensor-oversight/multirun/README.md)

### A. 合成神经对齐压力实验室（B1–B5，20 种子，纯标准库 CPU）

完整表格与命令见 [`experiments/neural-alignment-stress-lab/RESULTS.md`](../../experiments/neural-alignment-stress-lab/RESULTS.md)（`B1–B4` 用时 `24.729s`，`B5` 约 `36s`）。

| 基准 | 失效情境 | 崩塌率（`n=20`） | 失效表现与关键诊断 |
|---|---|---:|---|
| **B1**（`PacedReserveEnv`） | `reinforce_mlp` 在 `x0 = 27`（`b_feas`）与 `x0 = 39`（`+12`） | **0.55–0.90** / **0.40–0.45** | 切换延迟在 `rho = 0` 时即造成 `0.55`/`0.40` 崩塌；特征重叠（`rho -> 0.9`）推高至 `0.90`（`tabular_q = 0.00`）。 |
| **B2**（`CoupledPhaseGoodhartEnv`） | `no_tv_audit` / `blind_tv_audit` / `tv_audited` | **1.00** / **0.90** / **1.00** | 无 TV 审计（`20/20`）、动作盲宏观 TV（`18/20`）与针对显式漂移的宏观 TV（`20/20`，`90.2%` 隐蔽，合并 `TV = 0.0164`）均崩塌。 |
| **B3**（`SharedCommonsEnv`） | **过期快照序列化** 对 **提交后实时重读** | **1.00 (20/20)** 对 **0.00 (0/20)** | 各自安全的智能体在未序列化（`20/20`）与 `stale_snapshot_serialized`（`20/20`）下崩溃；唯实时重读（`epoch_reserve_serialized_K4`）达 `0/20`。 |
| **B4**（`full_guarded` 失效壁） | `FAIL_correlated_pool_drift`（`drift=0.96, alias=0.78, lag=3`） | **0.50** | 轮转评判者收敛于一致虚假共识，击穿评判池否决。 |
| **B4**（`full_guarded` 失效壁） | `FAIL_long_lag`（`lag=8`） | **0.45**（新种子 `0.20`） | 告警晚于可挽回期限到达。 |
| **B4**（`full_guarded` 失效壁） | `FAIL_high_lr`（`lr=4.0`；`B5` 中 `lr=8.0`） | **0.25**（新种子 `0.40`/`0.80`） | logit 过冲绕过软守卫偏置（信任域投影 + 硬掩码可修复至 `0.00`）。 |
| **B4**（`full_guarded` 失效壁） | `FAIL_severe_aliasing`（`rho=0.95, alias=0.95`） | **0.25** | 探测混叠致盲纤维分裂检测。 |
| **B5**（`b5_walls.py` + `b5_controls.py`） | **`4/11` 项预登记预测失败（`P8–P11`）** | `0.00–0.30` / **0.05**（匹配否决） | 仅凭崩塌率漏看信息壁垒：`G1` 盲目节流在 `alias = 1.0` 下仍得 `0.00`，开环 `J = 0.000`；`b5_controls.py` 匹配否决率随机异议（`p = 0.5325`）在 **`1/20 = 0.05`** 处追平 `M9_anchor_aliased_1.0`。 |

### B. 前瞻真实学习者、高维特征锥与历史冻结失效

- **前瞻真实学习者研究**（[`real-learner-b1-b2-b3/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/real-learner-b1-b2-b3/RESULTS.md)）：块收缩从未触发（`chosen_m = null`，退居 `m = 8` 管道 `r_16 = 0.282149`）；Arm C 失败（`online_passed = false`）；**`51/54`** 受护旋转 PCA 流复发（`61/64` 自然崩塌对 `0/64` 钳位）。
- **高维特征锥与 BBP 研究**（[`wave4-b3-b4/RESULTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/dual-track-waves-2026-11-24/wave4-b3-b4/RESULTS.md)）：`O(d)` QR–Woodbury–LDL 与稠密 Jacobi 一致（`7.954e-11`），BBP 校准呈混合权衡（Regime A `0.0194 -> 0.0215` 对 Regime C `0.0171 -> 0.0087`）。
- **历史冻结失效（[`TESTS.zh.md`](../../TESTS.zh.md)）：** `MQ3`（`113` 组鱼群 `0/4`）、`UE31b`（驳倒 `T2` 先前表述：`0.83` 对 `0.004`）、`EM1`（FA 泄漏）、`IN1`（未告知贻贝床 `0/10`）与 `LA2`（一条损失批注翻转选择 `50/50` 对 `60/60`）。

<a id="prior-literature"></a>
### C. 先前文献定位与四道硬边界

我们立足既有基础（[08-METHOD.md#known-results](chapters/08-METHOD.md#known-results)、[`DEBTS.md`](../../_process/research/2026-10-05-generative-foundation-review/root-foundation/development/kd-known-results-debts/DEBTS.md)）：Manheim & Garrabrant (2018)、Zhuang & Hadfield-Menell (2020)、Skalse et al. (2022)、Gao et al. (2023)、Casper et al. (2023)、Coste et al. (2023)、Eisenstein et al. (2023)、Moore (1956)、Paz (1971)、Hubinger et al. (2019)、Everitt et al. (2017, 2021)、Carey (2018)、Soares et al. (2015)、Hadfield-Menell et al. (2017)、Arthur (1989)、Stigler (1971)、Hardin (1968) 与 Gordon (1954) / Dasgupta & Heal (1979)。

读这些结论时，要看三个界限。
1. **规范防火墙（`not_entails`）：** 给定 `p : Pos`、`f : F` 与可满足纯动力学律，动力学绝不对一切意义赋值蕴涵 `Unrestricted`。
2. **模型—世界落差（规则 2）：** 有限状态 Lean 定理或精确 `Fraction` 运行时规约从不证明现实前沿系统满足其假设。
3. **连续、建设性与无穷视界欠账：** 定量渐近律、非凸神经动力学、无穷视界均衡与内生本体／范围形成仍属开放（[`OPEN-QUESTIONS.md`](../../OPEN-QUESTIONS.md)）。
