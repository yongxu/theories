# 多透镜表征总图（罗塞塔石碑）

[首页](../../README.zh.md) · [English](LENSES.md) · [一页](ONE-PAGE.zh.md) · [规范地图](CANONICAL-MAP.zh.md) · [道之所见（THEWAY）](../../THEWAY.md) · [对照表](results/atlas/CROSSWALK.zh.md) · [古文（第六章）](chapters/06-CLASSICAL-TEXTS.md) · [四问（英文）](chapters/08-METHOD.md#four-questions) · [对齐基础](ALIGNMENT-FOUNDATION.zh.md)

*AI 撰写的双语综合地图（2026 年 11 月 28 日），落实 Ren 于 2026 年 11 月 28 日确立的压缩与并读原则（[原话记录](../../sources/15-codex-theory-conversations/2026-11-28-distill-skeleton-keep-lenses-and-representations.md)），谨守 [AGENTS.md](../../AGENTS.md) 诸则。凡所引 Lean 定理皆在库内通过机器检验；凡跨传统、跨科学之对应皆属 AI 读法，逐条锚定于[对照表](results/atlas/CROSSWALK.md)（[中文导览](results/atlas/CROSSWALK.zh.md)），并照录其精确关系标签与对应止境（和非同）。全库实时模块与定理计数归由自动生成总账（[规范地图](CANONICAL-MAP.zh.md)、[结果总表](../../RESULTS.md)、[对照表](results/atlas/CROSSWALK.zh.md)）承载，本页有意不作硬编码重复，以免随合入漂移。*

---

<a id="principle"></a>
## 一、提炼骨架，保留透镜

整理一套庞大而严密的理论时，最易落入一种暗坑：为了追求“最精炼的一套讲法”，在压缩中不知不觉把其他看待同一展开的视角删掉了，最后只留下一种话语。我们立下的根本原则恰恰相反：**把共通的形式骨架一次提纯，同时在不同语言、传统与实践之间架起逐条可核的桥梁——绝不因一种表述显得更干脆，就抹去另一种活生生的看事之道。**

五副透镜各有其不可替代的来处与用处：

1. **形式数学（`L0–L3` Lean）：** 凭可检验的必然性为自身立据，不依赖任何权威或守门人。每条定理写明前提、反例与见证，并在统一的 `L0–L3` 元素周期表（[`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean)、[`UniversalKernel/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel/PeriodicTable.lean)）上标出：哪些律跨底物普适，哪些律一入非对易算子层便骤然断裂。同时依规则二，没有任何证明能替现实担保“某实际系统满足前提”，故每一行皆并列写明**可推翻该适用的经验观察**。
2. **AI 对齐与系统设计：** 把结构不变量译成可操作的架构准绳与陡峭的**失效壁垒**——指明奖励、监视器、评审池或跨代交接会在何处**骤然**失效（如 `T = N`、`L = 2N - 2`、共因失效或公开抽检表），而非平缓退化。
3. **中文“道理”（关系性母语）：** 中文天然擅长以过程、相待与生灭言事（**生生不息、道法自然、和而不同、同则不继**，乃至 [THEWAY.md](../../THEWAY.md) 所言*“万物相异而相成，相成而复生其异；和非归一，异非相离；生其所未生，而不绝其所由生”*），不必先将活的流转硬塞进孤立实体的壳里再勉强拼接。
4. **历史传统与诸门科学（和而不同 · 和非同）：** 人类诸子经典、宗教律例、控制论、物理学、生态学、经济学与逻辑学，各自从一角照见了同一展开中的部分机制。本图每一条跨传统引用均照录[对照表](results/atlas/CROSSWALK.md)已审定的关系标签——`agreement`（相合）、`scope`（定域）、`divergence`（相分）或 `contrary-reading`（反读），若无承继对应则标明对照表的**未承继结果** `not-carried`——并明白写清**“对应止于何处（和非同）”**。共用一词不等于同一，结构相合不等于义理相通，本图亦不替任何传统代言。
5. **双层行动指南：**
   - **第一层（未见全势先守其则）：** 当人、机构或 AI 尚未看清整张耦合网、速率赛跑与承担者时，足以护住底线的通用守则。
   - **第二层（见道明理，因势而行）：** 既已洞见展开之势，便不拘泥于死条文，而依实景与理性直接核验严格不等式（`T < N`、`L ≥ 2N - 1`、`floor + V_O + ifaceDraw ≤ reserve`）、证人根因独立性，并在 `not_entails` 防火墙外明言自己究竟把谁的单向损失算在内。

全篇措辞皆以[四问](chapters/08-METHOD.md#four-questions)自检：言同异必明所依之方面，言对待必作一关系之两端，言分立必示其据而不先设，言“更佳”必明其所据之次序与比较对象。

---

<a id="rosetta-table"></a>
## 二、十行罗塞塔总表（`L01`–`L10`）

| 编号 | 核心不变量 | 形式数学锚点与层级 | 对齐失效壁垒 | 中文道理 | 第一层守则 → 第二层见道而行 |
|---|---|---|---|---|---|
| **[L01](#l01)** | **选择性耦合与商盲区** | `Becoming.Flow.unselected_beyond_coupling`, `unselected_beyond_pool`；`L0–L2`（`L3` 非对易断裂） | 凡经由盲商分解的认证，必在同表异里分裂处失守；一有挪移余地，最优化即暗耗未读储备 | 所见之外，选莫能及；盲商合异，暗耗无声 | 先查指标之外漏掉了什么 → 核验 `Agree` 能否切开每道守卫分裂（`L3` 须计 `[A, B] ≠ 0` 扰动） |
| **[L02](#l02)** | **精确摘要与松弛关系损失** | `Becoming.OplaxHistory.exactCausal_lifts_implies_chi_surjective`, `DoubleKernel.guarded_oplax_sound`；`L0–L3`（Petz 恢复边界） | 宏观幻象存活：代理轨迹看似长生，底层所有具体微轨迹却在干预下尽数崩塌 | 括象必有所遗；唯合拍可复，失真则成虚象 | 绝不把压缩报表当无损证明 → 核验步进提升 / Beck–Chevalley（或量化 Petz 恢复缺口） |
| **[L03](#l03)** | **互补证人（和而不同 / 同则不继）** | `Becoming.Web.member_separates_all`, `HandoffOptionEntry.xor_viable_kernel`, `Reconfiguration.ready_iff_nonempty_separated`；`L0–L3` | 单维筛选必漏异或漂移；共用同一根因的评审纵有千名亦同瞬失效 | 和实生物，同则不继；众目同源，犹是一盲 | 保留来源与激励各异的独立审视者 → 核验联合异或解码与根因包络分离 |
| **[L04](#l04)** | **存活性量词与边界维系** | `Becoming.Viability.kernel_and_iff`, `OpenComposition.close_contract_kernel`, `hidden_coupling_interchange_failure`；`L0–L2`（`L3` 锥体） | 单体各自达标，合置后因未声明的暗耦合直坠归零；边界切分过细则接口开销吃光底线 | 存续在界，过粗则盲，过细则竭；暗连破局 | 组合模块前先亮明共用资源与监护预算 → 跨组合守住 `floor + V_O + ifaceDraw ≤ reserve` |
| **[L05](#l05)** | **接口与表征代价** | `Becoming.Pace.pace_law`（`L ≥ 2N - 1`）, `InterfaceBits`, `ScaleIrreducibility.PeriodicTable`；`L0–L3` | 步长不足 `2N - 1` 即外推必遇孪生反例；跨尺度提升迫使至少 `(m+1)^k` 个码字（即 `≥ k·log₂(m+1)` 比特）、中心秩跃迁与 `L3` 测量扰动 | 辨微有价，察久须时；未满其候，不可轻断 | 为观测本身留足预算，未满最短观察期不作定论 → 核验 `L ≥ 2N - 1`、码字数 `(m+1)^k`（`k·log₂(m+1)` 比特）与观测耗损 |
| **[L06](#l06)** | **共享暗耗与局账盲视** | `UnifiedDrawdown.parametric_local_accounts_depletion`, `World.ReadOffExchange.parametric_local_accounts_depletion`, `Web.Whole.family_excess_ends`；`L1–L2` | 各体局账零误差、单份未超再生，合取却将共享底物抽破门限并终结整体 | 各自守分，合取过生；局账皆平，共源已竭 | 绝不以各体私账无恙推论公域安全 → 以总合净取用对照受门限约束的共源再生 |
| **[L07](#l07)** | **须严格早于不可逆点检出（`T < N`）** | `Becoming.Web.readableInTime_iff`（`T < N`）, `UnifiedDrawdown.pooled_detects_before_collapse`, `FourReaders.mid_atThePoint`；`L1–L2` | 等号 `T = N` 已是绝壁：该步受护者形犹未倒，却已无任何可行路径可救 | 见微于未溃；及点而觉，虽存已晚 | 把警报安在表象溃败之前 → 严核严格不等式 `T_warn < N_ret`，切忌误把 `≤` 当安全 |
| **[L08](#l08)** | **元吸引子捕获锁定与重开** | `RuleCapture.uniform_locks`, `ClosedCapture.lock_outlives_loss`, `Thinned.inTime_turned` 与 `late_kept`, `EndogenousDetectionRace.race_in_time`；`L1–L2` | 仅凭既得份额单调重立之规则，纵使规外损失无尽增长仍永不松锁；过多数临界点后众觉亦枉然 | 循势定规，锁而不返；失势方觉，已无可挽 | 绝不让单一既得份额独掌改规权 → 算清读者众寡易位时点，趁未锁定前引入内生检出重开回路 |
| **[L09](#l09)** | **有成本交接、突击质询与表演性辨识** | `PerformativeRecognition.goodharted_premise_satisfaction_impossibility`, `static_probe_schedule_gamed`, `unanchored_selfRevision_certifies_any_collapse`, `SeamLoop.detected_upgrade_preserves_epoch_kernel_on_run`；`L1–L2` | 公开固定抽检表可被表里不一者满分骗过；无外锚的自修正能为任何崩塌发合格证；转轨开销可压垮底线 | 预知考期，则伪以应考；自证无锚，败亦可饰 | 坚持随机突击审验与外部不降级之锚，拒绝纯自证 → 核算转轨成本 `switchDraw` 并验证跨代锚定 |
| **[L10](#l10)** | **评价独立防火墙（`not_entails`）与生生之约** | `ReadsNoOrder.not_entails`, `ReadsOnlyDynamics.not_entails`, `SeamLoop.seamLoop_metaethical_firewall`, `unrestricted_iff_livingSignificance`；`L0–L3` | 纯动力学永不推出关切单向依存者；把“应当”偷渡进存活定理，只会遮蔽谁被排除在外 | 理明成败，不代立心；生生不息，公开所承 | 拒把“能活”或“最优”等同于“善” → 公开点明所取何源、所开所闭何路、谁在承担单向损失 |

---

## 三、十行多透镜深览（`L01`–`L10`）

<a id="l01"></a>
### L01 — 选择性耦合与商盲区

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.Flow.unselected_beyond_coupling`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Selection.lean) 与 [`Becoming.Flow.unselected_beyond_pool`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Selection.lean)（凡经由某个体或其评审池的耦合闭包所作的选择，对耦合闭包之外的部分有无在场皆选得一样）；[`Becoming.agree_refutes_factorizing_cert`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Frame.lean) 与 [`Becoming.widening_heals_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Frame.lean)（`Tier 0a` 商盲区总律与拓界愈盲当且仅当律）；[`Becoming.Optimum.least_of_room`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Optimum.lean)（一旦存在挪移余地 `Optimum.Room`，任何随耦合条件递增之次序的最优解，都会将未耦合条件压至合格集所能留下的最低点）。
  - *决定性前提：* 选择严格经由 `obs`/`Agree` 分解（`SelectsThrough` / `Agree` 不变性），且耦合坐标上交换守恒；暗耗推论则关键依赖于存在以未耦合存量换取耦合增益的“余地”（`Optimum.Room`）。
  - *见证与反例：* [`Becoming.Optimum.Drain.room_needed`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Optimum.lean)（若无余地，最优化未必耗减度外之物）；[`Becoming.SeamLoop.agree_refutes_factorizing_cert`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（`sharedFacadePlant` 同显异途见证）。
  - *底物层级与周期表边界：* 商盲区本身跨 **`L0–L3`** 普适成立——在 `L3` 体现为局域代数对换位子暗耗的盲视（[`QuantumOperatorLayer.commutant_drain_blind_to_local`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/SubalgebraBoundary.lean)、[`UniversalKernel.l3_commutant_drain_viability_split`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel/Instances.lean)）。然而，**经典的“无损加装传感器”在 `L3` 骤然断裂**：如 [`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean)（第三象限）与 [`UniversalKernel/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel/PeriodicTable.lean) 所证，非对易观测量（`[X, Z] ≠ 0`）既无联合 POVM 兼容表（[`QuantumOperatorLayer.pauli_xz_no_joint_povm`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean)），亦打破投影无扰动性（[`QuantumOperatorLayer.pauli_luders_disturbs_x`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/IncompatibleObservables.lean)），故在非对易层拓宽观测必伴随物理扰动代价。
  - *规则二可推翻观察：* 在一个确实存在挪移余地（`Optimum.Room`）、耦合与奖励固定的真实训练系统中，若逼近最优解反而系统性地使未读储备平均留得**更高**，则推翻此模型对该系统的对应（对照 [TESTS.zh.md](../../TESTS.zh.md) 中的 `T3` 与打破表格耦合的 `EM1` 函数逼近渗漏）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* 奖励模型、评判器与监控面板永远只看见其传感与训练耦合切出的那个“商空间”。一旦两条轨迹在所有可观指标上完全重合，而底层一条存活、一条暗耗归零（纤维分裂），**任何**经由该商空间分解的认证器都不可能同时做到精确可靠（exact-sound）与精确完备（exact-complete）——若要求可靠，则必在安全运行 `u₁` 上拒予认证；若要求完备，则必对崩塌运行 `u₂` 作出误放（`agree_refutes_factorizing_cert`）。
- **中文道理：**
  - **所见之外，选莫能及；盲商合异，暗耗无声。** 凡以一隅之度择天下之行者，度所不辨，行亦不顾；只要尚有拆东补西之余地，愈求度内之极致，愈把度外所赖的根基掏空。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [柏拉图洞穴寓言：奖赏善测影者](results/atlas/crosswalk/greek-roman.md#cx-greek-plato-cave)（`agreement` 相合，律）——只与墙上阴影耦合的奖赏体系，自然只选出最善预测阴影者，影外真境丝毫不入其选。*对应止于何处（和非同）：* 柏拉图立有至高无上的“善之理念”与返洞教化之义务；本论没有绝对顶层读法，不给定外设守卫便不能称阴影为“假”。
  - [卢曼（Luhmann）：封闭系统的共振](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-luhmann-resonance)（`agreement` 相合，读法）——生态危机唯有能折入社会各子系统自身符码（价格、法律、科研）时才会引发反应。*对应止于何处（和非同）：* 卢曼的沟通自创生论及“过度共振”超出本论关系耦合闭包的刻画。
  - [古德哈特（Goodhart）：调控重压下统计规律失效](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-goodhart-regularity)（`scope` 定域）——本论精确框定该效应成立的边界：须有余地、须在最优处。*对应止于何处（和非同）：* 古德哈特原论文针对货币调控下被调控者的策略性改行，而不止是静态单位挪移。
  - [黄宗羲《明夷待访录·田制三》：积累莫返](results/atlas/crosswalk/chinese-classical.md#cx-cc-huang-jilei-mofan)（`agreement` 相合，读法）——两税、一条鞭将旧目归并为一总数，名目一合便失其分际，后世遂不知所含而重征。*对应止于何处（和非同）：* 形式律刻画归并所失之区分与总数之盲，未推导新征何以一再加码的政治棘轮。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 把每一个优化目标都当作对指标之外一无所见的盲眼装置；放大选择压力前，先盘点哪些赖以存续的条件压根未接入指标。
  - *第二层（见道明理，因势而行）：* 逐项检验 `Agree` 是否真正切开一切生灭分界（`widening_heals_iff`），判断代理增益与储备耗损之间是否存在 `Optimum.Room`；若身处非对易场景（`L3`），则将观测引起的吕德斯扰动一并计入接口账本。

---

<a id="l02"></a>
### L02 — 精确摘要与松弛关系损失

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.OplaxHistory.exactCausal_lifts_implies_chi_surjective`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistoryBridges.lean)（具备步进提升 `abs.Lifts` 的精确因果抽象，给出微→宏投射 `exactAbsChainMap` 在始于 `π s` 的有根宏观轨迹上的右**端点**满射）；[`Becoming.OplaxHistory.exactCausal_lifts_implies_chain_lift`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistoryBridges.lean)（在同一前提下，任意始于 `π s` 的 `n` 步宏观轨迹 `y` 皆存在一条始于 `s` 的具体 `n` 步微观轨迹 `x`，满足 `exactAbsChainMap abs i n x = y`，每一步中间状态与动作逐一吻合）；[`Becoming.DoubleKernel.guarded_oplax_sound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DoubleKernel.lean)（受护松弛复合保持端点一致，而跨度比较映射 `OplaxHistory.chi F H K` 的双射见证同时认证拉回保持 `FImageIsPullback F H K` 与逐纤维 Beck–Chevalley 双射性）。
  - *决定性前提：* 上述两组定理涉及两个不同的比较映射：步进提升（`abs.Lifts`）配以具体微观起点 `s`（`left y = π s`）给出 `exactAbsChainMap` 的有根满射（`exactCausal_lifts_implies_chain_lift` / `exactCausal_lifts_implies_chi_surjective`），缺此前提则粗粒化与时间演化仅满足单向松弛交换（微观复合能投到宏观，宏观拼出的轨迹却未必能抬回微观）；而 `guarded_oplax_sound` 另取跨度比较映射 `OplaxHistory.chi F H K` 的双射见证，其比单纯满射更强，因它额外要求纤维上的单射性（满射但非单射的映射仍可为每条有根宏观轨迹给出具体微提升）。
  - *见证与反例：* [`Becoming.OplaxHistory.causalGoodhart_chi_non_surjective`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OplaxHistoryBridges.lean)——在 `boost` 干预下，宏观代理模型永保 `guardQ` 存活，但底层 3 步微观轨迹无一幸存（`χ` 非满射）。
  - *底物层级与周期表边界：* 跨 **`L0–L3`** 成立。进入 `L2`/`L3` 后，摘要是否无损便化为 **Petz / 贝叶斯恢复边界**：[`QuantumOperatorLayer.kl_zero_exact_reversibility`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean)、[`QuantumOperatorLayer.petz_condExp_exact_recovery`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean) 与 [`QuantumOperatorLayer.barnum_knill_petz_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean)（配以不可恢复见证 [`QuantumOperatorLayer.petz_ampDamp_nonrecovery_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean) 与 [`QuantumOperatorLayer.oplax_paced_petz_summary`](../../experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/PetzRecovery.lean)）。依 [`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean)（第四象限），`ε = 0` 近似摘要精确退化回 `L1` 精确摘要；而素朴的 Pinsker–Petz 不等式已在 `2×2` `Z` 退相干信道上被反例击穿（[规范地图](CANONICAL-MAP.zh.md)）。
  - *规则二可推翻观察：* 在一个已知微观到宏观不满足步进提升的真实系统上，若某粗摘要在跨分布干预下依然零失误地预测底层存续且从不产生虚构轨迹（反面实证可参 [TESTS.zh.md](../../TESTS.zh.md) 中拟谷盗 `UE31b` 反驳：三数宏观摘要漏掉了蛹态与成虫的结构动态）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **因果古德哈特与宏观虚像存活。** 若安全验证器或世界模型只跑在压缩表征上（评测分数、隐层探针、汇总报表），即使它在摘要空间里“证出”某策略万无一失，一旦施加真实干预，只要**步进提升**（`abs.Lifts`，即 `exactAbsChainMap` 在 `left y = π s` 有根轨迹上的满射性）失效，宏观复合便可拼出一条现实中并无具体微提升的轨迹（在 `CausalGoodhartWitness` 上此缺口恰落于看似存活的宏观代理轨迹，一般情形下提升失效亦可仅发生于不安全分支）；反之，跨度比较映射 `OplaxHistory.chi F H K` 仅失去单射性，不过留下多条微提升，本身并不造出无法提升的虚像。
- **中文道理：**
  - **括象必有所遗；唯合拍可复，失真则成虚象。** 摘要若失却微端步步承接之实，则表象虽完、实脉早断；循虚象以谋实路，犹按图索骥而涉深渊。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [怀特海（Whitehead）：错置具体性谬误](results/atlas/crosswalk/modern-philosophy.md#cx-modphil-whitehead-misplaced-concreteness)（`agreement` 相合，论题或方法）——把高阶抽象错认作活生生的具体实在，便遮蔽了抽象所舍弃的一切。*对应止于何处（和非同）：* 怀特海以“现实实有”与反对自然二分立为本体论；本论只通过显式的提升映射与纤维分裂检视抽象之失。
  - [正理派（Nyāya）“遍充”（`vyāpti`）与未察限定条件（`upādhi`）](results/atlas/crosswalk/other-indian.md#cx-oi-vyapti)（`scope` 定域）——由共现推出的规律一旦遇上未曾明列的隐藏条件（`upādhi`）便会分裂失效。*对应止于何处（和非同）：* 正理派的共相实在论与五支作法未予承继。
  - [Conant 与 Ashby：良调节器定理](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-good-regulator)（`divergence` 相分）——主张最简最优调节器必与被调系统同态。*对应止于何处（和非同）：* 本论证明的是**安全性**提升条件，而非最优同态性；且证明只要合并后的纤维所需动作相容，更粗的摘要完全够用。
  - [龙树《中论》第十三、二十四品：依缘假名与空亦非见](results/atlas/crosswalk/buddhist.md#cx-buddhist-mmk-24-18-designation-and-views)（`contrary-reading` 反读）——警示切莫把任何权宜名相乃至“空”本身执为定见。*对应止于何处（和非同）：* 中观宗旨在“离一切见”以息戏论，而本论是建构可检查、可证伪之模型与定律的理论工作。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 绝不单凭简化代理模型或评测摘要就签发安全放行；关键干预必须做端到端的真实落盘回放。
  - *第二层（见道明理，因势而行）：* 检验摘要映射在关键有根转移（`left y = π s`）上是否满足步进提升（`abs.Lifts`）以排除宏观虚像——唯在同时需要唯一提升与拉回等价时再验逐纤维 Beck–Chevalley 双射——或在概率/量子通道下实测 Petz / `χ²` 恢复缺口，把摘要损失当作显式扣项计入余裕。

---

<a id="l03"></a>
### L03 — 互补证人（和而不同 / 同则不继）

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.Web.member_separates_all`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SelectionPoolCore.lean)（位于 `Becoming.SelectionPoolCore`，经 `Becoming.SelectionPool` 重导出：池中只要有一位成员能分开两段历程，联合选择池便具备分开两者的能力）；[`Becoming.HandoffOptionEntry.xor_viable_kernel`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RecognitionRaceBridges.lean) 与 [`Becoming.HandoffOptionEntry.xor_operational_deadline_separation`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RecognitionRaceBridges.lean)（两通道联合解码能在全部世界保住 `Viability.Kernel`，而逐维贪婪单通道筛选在两通道上皆告失败）；[`Becoming.Reconfiguration.ready_iff_nonempty_separated`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Reconfiguration.lean)（评审者按**独立根因**计，不按名额人头计）；[`EncounterEntry.encounter_refines_and_preserves_entry`](../../experiments/integrated-correction/general-framework/generative-basis/lean/encounter-entry/EncounterEntry.lean)（开放准入在历次修订后依然保障新来者的公平进入与精化）。
  - *决定性前提：* 故障包络背后须有真实的根因独立性，且多通道信息须作**联合解码**而非各自孤立表决或简单复制。
  - *见证与反例：* [`Becoming.Reconfiguration.readiness_cases`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Reconfiguration.lean)、[`Becoming.Reconfiguration.same_cause_not_redundant`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Reconfiguration.lean)、[`Becoming.Reconfiguration.stale_envelope_accepts_shared`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Reconfiguration.lean) 与 [`Becoming.Reconfiguration.omitted_cause_breaks`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Reconfiguration.lean)——三位名义独立的评审只要把其中两位归并到同一根因之下，人头未减而就绪性立破；陈旧包络会错放共因合谋；未写入故障公式的漏计共因仍可一举击穿“就绪”阵容。
  - *底物层级与周期表边界：* 跨 **`L0–L3`** 成立，但在 **`L2 → L3`** 现出陡壁：[`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean)（第三象限）与 [`ScaleIrreducibility/OperatorBoundary.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/OperatorBoundary.lean) 证明，纠缠贝尔态 `bellPhiPlus` 与 `bellPhiMinus` 在双端约化态以及固定的计算基（`Z ⊗ Z`）联合分布（`localAndBasisSummary`）上完全相等，全局却截然分离（迹距为 `1`，`X ⊗ X` 期望值分别为 `+1` 与 `−1`，借 `l3_local_and_basis_summary_fails` 击穿一切 `< 1` 近似，且 `CHSH = 2√2 > 2`），表明局域边际加上单一固定基联合摘要必漏过量子纠缠关联。
  - *规则二可推翻观察：* 在真实系统中，若反复复制共用同一故障根因的同源评判器能持续消除相关盲区，或在交互式异或失效结构下逐维单通道筛选能系统媲美联合多通道检出（对照 [TESTS.zh.md](../../TESTS.zh.md) 中的 `LA2`）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **同质监督坍塌与异或盲区。** 用同一底座、同一语料或同一奖励模型多开几个“审查 AI”，只是徒增名目而非增加独立覆盖（`same_cause_not_redundant`）。更险的是交互式失效（例如随部署信号切换表现的伪装对齐）：单看任何一条边际通道都风平浪静（`greedyScreenPassA = false ∧ greedyScreenPassB = false`），唯有把互补通道拼在一起联合解读（`pairScreenPass = true`）才原形毕露。
- **中文道理：**
  - **和实生物，同则不继；众目同源，犹是一盲。** 史伯早已点破：五味相济方成羹，清浊相成方为乐；多方视角唯因所依不同而能互照盲处。若千口一辞皆出同源，名虽众而实为一，一隙既破则满盘皆崩。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [关系性自我与大同：和而非同（史伯《国语》）](results/atlas/crosswalk/relational-self-and-datong.md#cx-rsd-he-not-tong)（`scope` 定域）——汇集确有差异的视角恰增其差异所见，汇集雷同者一无所增。*对应止于何处（和非同）：* 脊柱并无“凡雷同必终结一切生成”的全称形上律；它证明的是精确的区分力与冗余界限。
  - [耆那教多面论（`anekāntavāda`）](results/atlas/crosswalk/other-indian.md#cx-oi-anekanta)（`scope` 定域）——每句判断只在特定方面（`syāt`）成立，偏执一端为全貌乃谬误之源。*对应止于何处（和非同）：* 本论不采七支逻辑，亦不预设各视角总能拼合为一幅全局图景（量子不可黏合已有明证）。
  - [四百宫廷先知与米该雅；《塔木德》疑全票一致](results/atlas/crosswalk/abrahamic-islamic.md#cx-abr-court-prophets-micaiah)（`agreement` 相合，读法）——同出一源的众口一词只增声势，不增触达。*对应止于何处（和非同）：* 形式评审律假设评审忠实，而经文重在欺骗、逆言之个人代价与事后方能验真。
  - [黄宗羲《明夷待访录·学校》：公其非是於学校](results/atlas/crosswalk/chinese-classical.md#cx-cc-huang-xuexiao)（`scope` 定域）——于朝廷好恶之外另立是非读者，并刺破“犹然循其名而立之”（名存而因并）。*对应止于何处（和非同）：* 黄氏诉诸三代黄金古制，且主张追毁私刻书版，反倒堵住了他者可读之门。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 绝不把出自同一训练脉络、同一数据或同一激励池的“全票通过”当安全背书；始终保留结构独立的异见渠道。
  - *第二层（见道明理，因势而行）：* 绘制审验阵容背后的根因故障图并核验包络分离（`ready_iff_nonempty_separated`），用多维联合检出替代单指标贪婪筛查（`xor_operational_deadline_separation`），并主动追查可能漏记的共同根因。

---

<a id="l04"></a>
### L04 — 存活性量词与边界维系

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.Viability.kernel_and_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/JointKeeping.lean)（全称不变核对合取精确分配：同时守住两道守卫，当且仅当各守其一）；[`Becoming.OpenComposition.close_contract_kernel`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenComposition.lean) 与 [`Becoming.OpenComposition.widen_interface_heals_blindness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenComposition.lean)（明示外部契约的开放组件复合后可闭合入 `Viability.Kernel`）；[`GenerativeViability.boundary_sweet_spot_sandwich`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/Core.lean) 与 [`GenerativeViability.headroom_gated_refinement_bound_and_kernel`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/Core.lean)（在非空承载表 `xs ≠ []`、`ifaceDraw` 随 `classCount` 单调不减且 `O_star` 精化 `O_coarse` 的前提下：若粗划分 `O_coarse` 在**某**状态上纤维余裕不足、过细划分 `O_fine` 因 `floor + ifaceDraw` 超出 `R_max`、而中间划分 `O_star` 满足 `floor + worstTotalBurden ≤ R_max`〔允许取等〕，则 `O_coarse` 在**某**状态上总负担失守、`O_fine` 在**每一**状态上总负担皆失守，且三者划分规模满足严格夹逼序 `classCount xs O_coarse < classCount xs O_star < classCount xs O_fine`）。
  - *决定性前提：* 复合组件之间凡有共用资源或耦合，必须全部显式抬升到声明接口 `Ext`（不得存在暗耦合），储备必须同时盖过生存底线、最坏动作余裕与界面维持开销；而严格划分规模夹逼定理还须具备非空承载表 `xs ≠ []`、`Refines xs O_star O_coarse` 与 `ifaceDraw` 随 `classCount` 单调。
  - *见证与反例：* [`Becoming.OpenComposition.hidden_coupling_interchange_failure`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenComposition.lean)——单体运行时稳守 `Viability.Kernel`（恒 `≥ 3`），但与一个暗共底层存量的组件拼合后，复合轨道在第 `4` 步轰然归 `0`。
  - *底物层级与周期表边界：* 组合存活性核在 **`L0–L2`** 成立，并经由 [`UniversalKernel.ContractiveTube`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel/Base.lean) 抬升至 `L2` Dobrushin 收缩与 `L3` 严格 CPTP 收缩（但在 `α = 1` 幺正演化下失效）。在 `L3`，动态子代数拓界（`GenerativeViability.DynamicSubalgebraBoundary`）可消除换位子盲区损失，同时把吕德斯测量扰动记作 `ifaceDraw`。
  - *规则二可推翻观察：* 若一个储备有限的真实开放系统可以无上限地细分其观测界限而毫不消耗维系开销，或者两个未声明共用瓶颈的个体在单独认证后拼合仍恒保存活（对照 [规范地图](CANONICAL-MAP.zh.md) 中 `generative-viability-lab` 的 `H1–H5`，其中保留了失败的 `H3` 与 `H5`）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **暗耦合组合失效与双壁存活性锥。** 单独测试每一个智能体或子模块都“合格”，一旦把它们放到共享算力、人类注意力、公共信任或生态承载力这一暗耦合瓶颈上同场运转，安全保证便立刻瓦解（`hidden_coupling_interchange_failure`）。反之，若试图“事无巨细全部拉满监控”，又会撞上另一堵墙——观测与协调开销（`ifaceDraw`）先一步耗穿生存底线。
- **中文道理：**
  - **存续在界，过粗则盲，过细则竭；暗连破局。** 凡活物能常立于流变，非靠铁桶般封闭，乃靠在吐纳之间守住一道恰如其分的活界：界太疏则险恶混同而不知避，界太密则自耗精血而先匮；两体若暗牵一脉却各自报安，并置之际必同倾。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [Aubin：存活性核与不变核](results/atlas/crosswalk/dynamics-physics-complexity.md#cx-dpc-viability)（`agreement` 相合，律）——使每条允许演化永不出界的最大集合即不变核（`Viability.Kernel`）。*对应止于何处（和非同）：* Aubin 在分支连续系统上的存在性存活性核（“至少存在一条路径不出界”）与切锥条件，不同于本论全称不变核。
  - [薛定谔与普里戈金：靠通流维持秩序的开放系统](results/atlas/crosswalk/dynamics-physics-complexity.md#cx-dpc-prigogine-open)（`agreement` 相合，律）——持续被取用的有限封闭族，若无外源补给则必不能永续。*对应止于何处（和非同）：* 热力学连续相空间中的熵产生率超出离散计数平衡律。
  - [马图拉纳与瓦雷拉：自创生（Autopoiesis）](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-autopoiesis)（`divergence` 相分）——以“组织封闭、物质开放的自我生产”定义生命。*对应止于何处（和非同）：* 本论坦承 `OpenComponent` 模型尚处于自创生组织闭环之下，也不以自创生作为“生命”的唯一定义。
  - [汉斯·约纳斯（Hans Jonas）：新陈代谢与“有求之自由”](results/atlas/crosswalk/modern-philosophy.md#cx-modphil-jonas-needful-freedom)（`agreement` 相合，律）——形式借质料之流转而存续，不拘于一时之物却刻刻须有所资。*对应止于何处（和非同）：* 约纳斯由代谢直接推出内在关切与价值，本论在 `not_entails` 防火墙（[L10](#l10)）处将其严格分开。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 把两个各自过审的模块合装上线前，先列出二者触及的一切共享底物，并为监控与协调本身预留硬预算。
  - *第二层（见道明理，因势而行）：* 逐项核算可行锥不等式 `floor + V_O(b) + ifaceDraw(O) ≤ reserve`，凡要精细化观测划分皆先过探针后余裕门控（`headroom_gated_refinement_bound_and_kernel`），并将全部共用瓶颈显式写入 `Ext` 接口。

---

<a id="l05"></a>
### L05 — 接口与表征代价

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.Pace.pace_law`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Pace.lean)（`StretchFixes O N L ↔ N + N - 1 ≤ L`：要由前缀唯一锁定任意两条至多 `N` 态的历程，观察步长必不少于 `2N - 1`，恰为充要）；[`Becoming.InterfaceBits.cc_sandwich`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interface-bits/InterfaceBits.lean)（`chiCC2 G ≤ chi G ≤ 2 * chiCC2 G`，其中 `chiCC2` 为每格内各顶点至多只有一个其他可混淆邻点的最少划分格数）、[`Becoming.InterfaceBits.c7Pow_log_rate_le`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interface-bits/InterfaceBits.lean)（`C₇` 有限强幂对数速率**上界** `log₂(χ(C₇^n)) / n ≤ (1/2) log₂ 5 + log₂ 3 / n`）与 [`Becoming.InterfaceBits.c2_collapse_indep_lower_bound`](../../experiments/integrated-correction/general-framework/generative-basis/lean/interface-bits/InterfaceBits.lean)（`c2PhaseConf n` 上的零误差着色至少需要 `2^n` 个接口**符号**）；[`Becoming.ScaleIrreducibility.PeriodicTable.scale_irreducibility_periodic_table`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean)（第一象限：在 `0 ≤ ε < 1/2` 下，催化族要求**码字数**至少 `(m + 1) ^ k ≤ codes.card`、**码长**至少 `k * log₂(m + 1) ≤ bits codes.card`〔固定 `m` 时随 `k` 线性增长〕，并列 `ScaleLiftHierarchyLaw k`）。
  - *决定性前提：* 已知有限状态/层级上界 `N`（或满足 `1 ≤ m` 与 `0 ≤ ε < 1/2` 的催化层级深度 `k`），且观测字母表至少含两个可辨值（`x ≠ y`）。
  - *见证与反例：* [`Becoming.Identification.bounded_agree_exact`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Identification.lean)（构造出两条 `N` 态历程，前 `2N - 2` 次观测——从 `0` 计的下标 `0` 至 `2N - 3`——丝毫不差，首次分歧恰发生在从 `0` 计的下标 `2N - 2`，即第 `2N - 1` 次观测）；[`GenerativeViability.boundary_sweet_spot_sandwich`](../../experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/GenerativeViability/Core.lean)（过细划分因 `ifaceDraw` 超过 `R_max` 而失守）。
  - *底物层级与周期表边界：* 码字数与比特长度下界跨 **`L0–L3`** 成立。而在 **`L2 → L3`**，[`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean) 再立两道纯非对易壁垒：量子态不可通用克隆/广播（对比经典 `L2` 分布由 `l2_classical_universal_broadcastable` 自由广播），以及 Type I 子代数中心维数的严格尺度跃迁 `finrank (centerAlgebra k) < finrank (centerAlgebra (k + 1))` 叠加吕德斯测量扰动（`luders_nondisturb_iff_commute`）。
  - *规则二可推翻观察：* 在不附加额外结构先验的对抗性 `N` 态系统中，经验上用严格少于 `2N - 1` 次观测就稳健锁定其全部未来轨迹（对照 `SurvivalDistinguishability` 的 `|S| - 1` Krylov 步下界，以及 [规范地图](CANONICAL-MAP.zh.md) 中 `real-learner-b1-b2-b3` 旋转 PCA 流下的反复复发）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **过早外推与码容指数膨胀 / 比特长度线性增长。** 仅凭 `2N - 2` 次观测就给 `N` 模态智能体下长期安全定论，必然撞上孪生歧义——潜伏模态可在下标 `0 .. 2N - 3` 处处伪装，直到从 `0` 计的下标 `2N - 2`（即第 `2N - 1` 次观测）才露爪。反之，跨尺度追踪催化交互迫使至少 `(m + 1)^k` 个不同码字（即至少 `k · log₂(m + 1)` 比特，固定 `m` 时随 `k` 线性增长）；若盲目加细，不是审得太短看不出异动，就是审得太重把自身储备先吃垮。
- **中文道理：**
  - **辨微有价，察久须时；未满其候，不可轻断。** 观人观势皆有火候：火候未及 `2N - 1` 之数，真伪尚能同形；若不问代价一味苛察毫末，则察未竟而力先竭。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [艾什比（Ashby）：必要多样性定律](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-ashby-requisite-variety)（`agreement` 相合，律）——唯有足够多样的调节/接口，方能吸收扰动的多样性。*对应止于何处（和非同）：* 艾什比经典定律以熵不等式界定结果多样性，本论的 `pace_law` 与 `InterfaceBits` 则直接界定观察步长与混淆图码容。
  - [塞克斯都·恩披里柯（Sextus Empiricus）：归纳无法穷尽个体](results/atlas/crosswalk/greek-roman.md#cx-greek-sextus-induction)（`scope` 定域）——精确划出归纳之界：一旦给定状态数上界 `N`，归纳在 `2N - 1` 处即化为演绎；若无此界，任何有限前缀皆定不了未试之步。*对应止于何处（和非同）：* 怀疑派追问“状态上界 `N` 本身凭何立据”并归于悬置判断，而本定理把 `N` 明列为前提。
  - [Carlson 与 Doyle：高度优化容忍（HOT：强于常而脆于异）](results/atlas/crosswalk/dynamics-physics-complexity.md#cx-dpc-hot)（`agreement` 相合，读法）——把有限接口容量全压在常见扰动上，就会把脆弱性集中推给未建模的意外。*对应止于何处（和非同）：* HOT 依赖事件概率分布导出幂律尾，本论离散律不预设事件分布。
  - [泰因特（Tainter）：复杂性边际收益递减](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-tainter-complexity)（`not-carried` 未承继）——*明示无对应（和非同）：* 尽管 `ifaceDraw` 会在有限存活性锥中惩罚过细划分，本论**既未主张也未证明**泰因特关于社会复杂性边际报酬普遍递减的历史宏观定律。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 短窗口内的满分评测只算“暂未证伪”，不算泛化保证；同时给审计复杂度设硬顶，绝不让监控本身压垮系统余裕。
  - *第二层（见道明理，因势而行）：* 按真实潜模态规模配齐观察窗（`L ≥ 2N - 1`，`L2` 下按 `|S| - 1` Krylov 步），追踪跨尺度提升下的码字数 `(m + 1)^k` 与比特长度 `k · log₂(m + 1)`，并果断剪除只增 `ifaceDraw` 却降不了最坏损失 `V_O` 的冗余切分。

---

<a id="l06"></a>
### L06 — 共享暗耗与局账盲视

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.UnifiedDrawdown.parametric_local_accounts_depletion`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnifiedDrawdownBridges.lean) 及其新近在交换世界自动消去绑定前提的版本 [`Becoming.World.ReadOffExchange.parametric_local_accounts_depletion`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ExtensionOverExchange.lean)（在任何由交换关系读出的世界中，局域守恒、唯活者给与活性依持均由读法自动成立）；[`Becoming.Web.Whole.family_excess_ends`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Wholes.lean) 与 [`Becoming.World.ReadOffExchange.family_excess_ends`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OverExchange.lean)（当合取连续 `n` 步超过受门限约束的再生且初始存量 `< n + m` 时，一切需要 `≥ m` 的依存者及托赖其上的整体皆归终结）。
  - *决定性前提：* 在该定理的完整前提下——包含局域存量/交换平衡，匹配的预测（`predictEq`）、选择（`choiceEq`）、偏好（`prefEq`）与菜单归属（`menuMem`），单户取用不逾再生（`take ≤ given`，允许取等），诸体合取超逾余给 `d`（`restGiven + d ≤ sumDraws`），初始存量 `< n * d + m`，受门限 `m ≤ need` 制约之依持，以及共享底物 `cSub` 落在各体耦合族 `fam i` 之外（`¬ cSub ∈ fam i`）——`parametric_local_accounts_depletion` **导出** `localError = 0`、`risk = 0`、`WithinOwn` 与 `¬ WithinJoint`，并导出底物跌破门限（`level n cSub < m`）及终结（`¬ W.active (n + k) g`）。
  - *见证与建设性对偶：* [`Becoming.UnifiedDrawdown.OverdrawSeparationWitness.witness_bundle`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnifiedDrawdown.lean)（第 1 步即越界透支并令存量崩塌归零）；建设性恢复见 [`Becoming.UnifiedDrawdown.pooled_restraint_restores_viability`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnifiedDrawdownBridges.lean) 与 [`Becoming.UnifiedDrawdown.OpenCompositionBridge.FleetWitness.witness_bundle`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnifiedDrawdown.lean)。
  - *底物层级：* **`L1–L2`**（`Becoming` 中的离散自然数交换计数，经由 `L2` `QuantitativeTransfer` 拓展至实数速率与余裕，并在 `real-pipeline-audit` Phase 2 的 SQLite WAL 并发队列留出实验中检验）。
  - *规则二可推翻观察：* 一个真实共享再生底物在持续联合超取下跌破事先测定的再生门限 `m`，却在无外部补给、无减取的情况下自行复原（对照 [TESTS.zh.md](../../TESTS.zh.md) 中 `T1` 诸测试及未通过整项检验的诚实记录）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **多体外部性与局域自由能盲视。** 每一家实验室、每一个智能体乃至每一个局部主动推理策略，都可以把自己的局域预测误差压到零、把局部风险压到零、把单体取用稳控在单份再生以内（`take ≤ given`，允许取等）——但众人合取仍会悄无声息地把共享的生态、语料信任、算力能源或社会底座抽穿门限 `m`，最后连同全体一并倾覆。
- **中文道理：**
  - **各自守分，合取过生；局账皆平，共源已竭。** 人人低头看私账，分毫不亏、规矩森严，殊不知众口同饮一井，合汲已越泉涌之速；待井泉枯破底线，最守分者亦同枯槁。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [梅多斯（Meadows）：缺失反馈之公地悲剧](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-trap-tragedy-missing-feedback)（`scope` 定域）——共享底物缺少回返反馈致使合取侵蚀。*对应止于何处（和非同）：* 本论进一步证出，哪怕接上反馈，只要无人具有关键扭转权或其余取用者已压倒再生，耗竭依然照旧；也不将“劝谕”当作可靠出路。
  - [亚里士多德与修昔底德：众人共有者最乏照料](results/atlas/crosswalk/greek-roman.md#cx-greek-common-neglect)（`agreement` 相合，律）——每人单看自己那一份都“不差我这点”，合起来却毁坏公利。*对应止于何处（和非同）：* 亚里士多德由此主张“私产公用、以友爱与法度养之”，而本论不规定产权制度，也不断言公域必然乏人照料。
  - [马克思：土壤新陈代谢断裂](results/atlas/crosswalk/modern-philosophy.md#cx-modphil-marx-metabolic-rift)（`agreement` 相合，律）——核算体系若漏记自身所赖的再生条件，便会在日常运转中掏空自身根基。*对应止于何处（和非同）：* 马克思对城乡地租与价值形式的历史分析，远超本论中性的交换计数模型。
  - [基默尔（Kimmerer）：有礼之采（The Honorable Harvest）](results/atlas/crosswalk/indigenous-african.md#cx-indaf-honorable-harvest)（`scope` 定域）——“不取首株与末株、不过半数、只取所需”等采撷戒律，正是不必精算存量即可守底的第一层稳健上界。*对应止于何处（和非同）：* 将被采之物视作可应允或拒绝的活体亲族，以及感恩回赠之伦理，超出自然数流算术之外。
  - [奥斯特罗姆（Ostrom）：社群以可修订规则治理公地](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-ostrom-commons)（`agreement` 相合，读法）——边界规则与共管监测给出公地不溃的现实路径。*对应止于何处（和非同）：* 本论提醒“规则可以一直被守着，却仍是错规则”（若定在再生带之外），且未将分级惩戒与多中心田野经验全数形式化。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 绝不以“每个参与者都合规”推断整体安全；并发放量之前，先立共享底物的总账硬顶。
  - *第二层（见道明理，因势而行）：* 核验联合净取用是否落在门限再生之内（`WithinJoint` 而非仅 `WithinOwn`），把至少一条共享监视器接入 `cSub`（`pooled_restraint_restores_viability`），并以串行化/预留机制杜绝陈旧并发读取竞抽同一存量（`real-pipeline-audit` Phase 2）。

---

<a id="l07"></a>
### L07 — 须严格早于不可逆点检出（`T < N`）

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.Web.readableInTime_iff`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/DeadlineCore.lean)（`W.ReadableInTime group feasible keeps l l' ↔ T < N`：能及时读出并挽回，**当且仅当**首次区分步 `T` 严格小于不可回返点 `N`）；[`Becoming.UnifiedDrawdown.pooled_detects_before_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/UnifiedDrawdown.lean)（将单户盲视、`member_separates_all` 与 `T_warn < N_ret` 贯通，给出可恢复性认证）。
  - *决定性前提：* **严格不等式 `T < N`**——其中 `T` 是监控池首次把耗竭轨迹与安全轨迹分开的时刻，`N` 是丧失可恢复性的精确断点（`NoReturnAt`）。
  - *见证与反例：* [`Becoming.FourReaders.mid_atThePoint`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadOffInTime.lean)——**等号 `T = N = 3` 即是陡峭失效壁垒**：中位仪尺恰在第 `3` 步察觉异常，彼时栖居者形体犹存（`Admits ... 3 .dweller`），`ReadableInTime` 却已为假！与 [`Becoming.FourReaders.near_inTime`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadOffInTime.lean)（`T = 2 < 3`，及时可救）及 [`Becoming.FourReaders.dweller_late`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ReadOffInTime.lean)（`T = 4 > 3`，等到承受者自身倒下才察觉已晚过头）形成尖锐对照。
  - *底物层级：* **`L1–L2`**（`DeadlineCore` / `ReadOffInTime` / `PacedStock` 的离散步钟，延伸至 `L2` `AlignmentReals` / `QuantitativeTransfer` 的连续惯性与样本滞后壁垒）。
  - *规则二可推翻观察：* 在尝试挽回前，先依据建模的执行约束与耗竭速率独立估算不可回返点 `N`；若某项仅在 `T ≥ N` 时触发的干预未借助模型外救援却仍成功挽回系统，则该观察推翻所作的 `N` 独立估计或推翻所建模的可行动作集（反面警示见 [规范地图](CANONICAL-MAP.zh.md) `real-pipeline-audit` Phase 2 Regime 3 次节律潜行脉冲：即便串行化门控也 `40/40` 全数崩塌）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **`T = N` 刀锋壁垒与“灭绝债”错觉。** 等到受影响者自身出现惨烈后果才拉响警报（`dweller_late`），甚至等到恰好踏上 `T = N` 临界点的那一刻才惊醒（`mid_atThePoint`），尽管屏幕上万物看似尚在运转，实则覆水难收。凡盯着症状而非上游余裕的警报，必败于执行滞后。
- **中文道理：**
  - **见微于未溃；及点而觉，虽存已晚。** 大厦将倾，绝非梁折之日始不可救；恰在 `T = N` 之瞬，栋宇犹立而势已去。所谓“防微杜渐”，落到硬结构上就是这一道严峻的 `<` 而非 `≤`。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [科林里奇控制困境（Collingridge's dilemma）](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-collingridge-dilemma)（`agreement` 相合，律）——技术初生时易改而不知其害，害象既明则已盘根错节而难改。*对应止于何处（和非同）：* 本论以“晚读”为前提证出精确关窗步 `N`；科林里奇的认识论一角与政策可逆性处方超出本定理本身。
  - [生态学“灭绝债”（Extinction debt）](results/atlas/crosswalk/ecology-evolution.md#cx-ecoevo-extinction-debt)（`agreement` 相合，读法）及[以灭绝债反驳“当下存续即证安全”](results/atlas/crosswalk/ecology-evolution.md#cx-ecoevo-extinction-debt-against-persistence)（`divergence` 相分）——物种眼下犹在，栖息地削减却已注定其数代后灭绝（正是 `mid_atThePoint` 的活例）。*对应止于何处（和非同）：* 生态学中的竞争等级序（强竞争弱扩散者先亡）与具体驰豫世代数未纳入本模型，且漫长暂态会干扰对 `T1` 的田野判读。
  - [Scheffer 等：早期预警信号的触达边界](results/atlas/crosswalk/dynamics-physics-complexity.md#cx-dpc-warning-reach)（`scope` 定域）——临界减速只显现在耦合于临界模态的变量中，不现于未耦合依存者。*对应止于何处（和非同）：* 强噪声或混沌引发的无局域分岔突变（Hastings & Wysham）属本论离散无预警机制之外。
  - [《国语·周语下》“从善如登，从恶如崩”与司马光《训俭示康》](results/atlas/crosswalk/chinese-classical.md#cx-cc-congshan-rudeng)（`scope` 定域）——倾覆之速远胜复建，跌破底线便难自返。*对应止于何处（和非同）：* 古训言道德习气升降之常情，本论则给出存量跌穿与净补给恢复的精确步数边界。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 绝不拿保护对象已经显露损伤作为干预开关；把预警前移到上游储备，并让复核节律远短于耗竭周期。
  - *第二层（见道明理，因势而行）：* 实算含传感与执行延迟在内的首次检出时点 `T_warn` 与可恢复截止点 `N_ret`，死守**严格**不等式 `T_warn < N_ret`——凡见 `T_warn = N_ret` 即视为已然失守（`mid_atThePoint`）。

---

<a id="l08"></a>
### L08 — 元吸引子捕获锁定与重开

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.RuleCapture.uniform_locks`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/RuleCapture.lean)（当偏向规则下选择不降低受偏份额、规则读数随该份额单调上升、**每次重读皆偏向** `∀ x g, favours (h x g)` 且存在**两处先后读取步** `r < r'` 时，历程自第 `r' + 1` 步起进入 `Locked`）；[`Becoming.ClosedCapture.lock_outlives_loss`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean)（给定 `Raises`、`ReadsShare`、**`favours` 的上闭性** `M.le g g' → favours g → favours g'`、`Accrues`，且从**已锁定**配置 `Locked` 及规外未读损失出发：每一步 `t` 的损失**至少为 `b + t`**〔允许取等，从而随 `t` 增长无上界〕，而锁定的规则与受偏份额永不下降）；[`Becoming.ClosedCapture.Thinned.inTime_turned`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean) 对比 [`Becoming.ClosedCapture.Thinned.late_kept`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean)（`Thinned` 上的两条具体见证历程，对照非受偏读者在承载者成多数**之前**读到损失而永久转向，与晚至其成多数**之后**方读而永锁不返）；[`Becoming.EndogenousDetectionRace.race_in_time`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean)（具体 `w1Race` 见证：`wEndo` 上 1 个承载者对 20 个他者，无外部引导的学习者在 `τ = 4` 注册时第 4、5 步承载者仍不超过他者，遂自 `t = 5` 起永久扭转规则并恒保存量 `10 ≥ 6`）。
  - *决定性前提：* 借 `uniform_locks` 形成锁定须同时满足 `Raises`、`ReadsShare`、每次重读皆偏向以及两处先后读取步 `r < r'`；在无界损失下维持锁定（`lock_outlives_loss`）须自 `Locked` 出发，并具 `Raises`、`ReadsShare`、`favours` 上闭性、`Unread` 与 `Accrues`。在所规定的镜像池读规动力学下（`Thinned.turned_iff`，要求镜像读数 `w.carrier = u.other`、`w.other = u.carrier`，严格偏向承载者 `u.other < u.carrier`，满足 `N ≤ loss` 的有效读取步 `reads r = true` 及规定生效规则），永久转向当且仅当该读取步上他者不少于承载者（具体由 `inTime_turned`、`late_kept` 与 `w1Race` 见证 `race_in_time` 所展）。
  - *见证与反例：* [`Becoming.ClosedCapture.Thinned.late_kept`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/ClosedCapture.lean)（具体历程：第 3 步起全部他者均读到日增之损，却因承载者已居多数而永锁）；[`Becoming.EndogenousDetectionRace.race_late_after_registration`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean) 与 [`Becoming.EndogenousDetectionRace.capture_locks_registration`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EndogenousDetectionRace.lean)。
  - *底物层级：* **`L1–L2`**（零公理预序与两类计数定理位于 `RuleCapture` / `ClosedCapture` / `EndogenousDetectionRace`；`L2` 引入随机漂移与噪声逃逸，且明示噪声可以冲出部分确定性锁）。
  - *规则二可推翻观察：* 在一个无漂移且满足 `Locked`（或 `Raises`、`ReadsShare`、一致偏向与两处先后读取步）并兼有 `favours` 上闭性、`Unread` 与 `Accrues` 的真实制度或训练评判回路中，既得选择者仅凭未读证据就主动弃用锁定度量，而读者构成与改规方式毫无变动（对照 [一页](ONE-PAGE.zh.md) 与 [TESTS.zh.md](../../TESTS.zh.md) 中迫使收紧 `T7` 漂移条款的 `LA2` 上下文评判反例）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **元吸引子锁死。** 当训练迭代、市场竞胜、评审委员会或治理章程不断从上一轮赢家之中重新定出下一轮评判标准，系统便沦为自我封死的元吸引子。在这类按份额加权的镜像池读规动力学下（`Thinned.turned_iff`、`late_kept`），**一旦承载者吞没了评判池的多数席位，哪怕外界人尽皆知正在滑向深渊，锁死依然纹丝不动**——除非改写读规机制本身，否则重开必须跑赢众寡易位之钟（`inTime_turned` / `race_in_time`）。
- **中文道理：**
  - **循势定规，锁而不返；失势方觉，已无可挽。** 若规矩只从既胜之份额里重立，便成“胜者立尺、尺护胜者”的死扣；尺外之损日积如山，尺内仍一片升平。待局势已倾、旧势占据多数席位之后方才惊呼，纵使人人睁眼，亦无力回天。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [梅多斯与彼得·圣吉：富者愈富（Success to the successful）](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-trap-success-to-the-successful)（`scope` 定域）——自我强化的胜者回路终成排他锁死。*对应止于何处（和非同）：* 本论精确析出 `Raises`、`ReadsShare`、`Unread` 三项条件及噪声破锁边界，而梅多斯以资源滚雪球与反垄断为论，机理各有侧重。
  - [阿西莫格鲁与罗宾逊：精英吸收名义制度改革](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-acemoglu-persistence)（`scope` 定域）——份额与读规机制未动时，单改表层条文会在下一轮读规时被吸回原锁（`reform_absorbed`）。*对应止于何处（和非同）：* 原文献机理是法定权力与事实权力间的替代投资，本论机理则是按份额单调读规。
  - [卢卡斯批判反照本论捕获律的常数假设](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-lucas-against-constants)（`contrary-reading` 反读）——*珍贵的自省之镜：* 捕获定理将 `hi`、`lo` 与读规函数当作跨改革常数，而在真实制度变迁中，行动者自身的应对规则也会随之改变。
  - [费希尔失控性选择**不是**闭合捕获](results/atlas/crosswalk/ecology-evolution.md#cx-ecoevo-fisher-runaway-cost-is-read)（`divergence` 相分）——*清晰的“和非同”标界：* 生物性选择中的生存代价直接进入子代计数，打破了 `Unread` 前提，故闭合捕获定理并不适用。
  - [伊本·赫勒敦（Ibn Khaldun）：君主独揽荣光、以门客代宗族](results/atlas/crosswalk/abrahamic-islamic.md#cx-abr-khaldun-ruler-replaces-kin)（`scope` 定域）——把原本可谏的宗族读者换成依附君主的门客，改写了谁在读规。*对应止于何处（和非同）：* 赫勒敦预言王朝必然衰亡，而 `lock_outlives_loss` 揭示只要未撞上受门限制约的依存，锁死竟可长期延续。
  - [佛教无明与爱之轮回及明起解脱](results/atlas/crosswalk/buddhist.md#cx-buddhist-wheel-closed-loop-ming-exit)（`divergence` 相分）——同具闭环与“明”出之喻。*对应止于何处（和非同）：* 阿含经所言为单支心流之惑业相续，意在“相续灭”以尽苦边；闭合捕获则言份额定规之选择锁死，意在重开健康延续。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 把“怎么选”与“为之而选”隔开；绝不允许某项指标的唯一既得受益者独掌修订该指标的评审席位、数据集或权重更新。
  - *第二层（见道明理，因势而行）：* 逐项核对 `Raises`、`ReadsShare`、`Unread` 三锁，测算承载者吞没多数的截止步（`inTime_turned` 对照 `late_kept`），并在锁门合拢前将内生储备检出器硬接入改规回路（`race_in_time`）。

---

<a id="l09"></a>
### L09 — 有成本交接、突击质询与表演性辨识

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.PerformativeRecognition.goodharted_premise_satisfaction_impossibility`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean)（表里不一的伪装体在全部前 `T` 步观测上与诚实系统分毫不差，累积代理收益还严格更高，却在底层把储备抽干归 `0`）；[`Becoming.PerformativeRecognition.static_probe_schedule_gamed`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean)（对**任何**公开已知且满足 `R₀ ≤ unprobedCount sched H` 的确定性抽检表 `sched`，知表伪装体在全部时刻 `t` 上 100% 通过一切检验，并在第 `H` 步令底物归 `0`）；[`Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PerformativeRecognition.lean)（建设性对偶：面对满足 `expected true ≠ expected false` 的二元私有质询，在任意存活状态 `1 ≤ s.sub` 下，**每个固定的**对 `c` 盲视的伪装体皆会在至少一条质询位 `c : Bool`（该位可依赖于该伪装体）上被擒获并保住 `1 ≤ sub`，而诚实策略在两条质询位上皆通过且保住 `Viability.Kernel`）；[`Becoming.OpenEndedComposition.unanchored_selfRevision_certifies_any_collapse`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/OpenEndedTransformBridge.lean)（缺乏外部不降级之锚时，将安全谓词自 `T_dead` 起改写为 `True` 即可为任何满足 `GoodUntil` 与 `ZeroLevelTurnover` 的运行颁证，不论其存量自 `T_dead` 起如何崩塌）；[`Becoming.SeamLoop.detected_upgrade_preserves_epoch_kernel_on_run`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean) 及其计入切换代价的版本 [`Becoming.SeamLoop.detected_upgrade_preserves_switchover_kernel_on_run`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（**给定**步进映射运行 `hStep`、单调 `F.G` 与检出触发的 `SwitchoverHandoffGate` 升级 `hFired`/`hTrigger`，升级后的运行自 `t_det + 1` 起进入 `Viability.Kernel` 并保持 `AnchorStep`——属单向充分定理，而非仅凭储备即可逆推之必要条件）。
  - *决定性前提与组合设计：* 以下三项并非单一证明的联合必要条件，而是各自独立前提下对应三堵失效壁垒的互补充分机制：（1）对被测伪装体保密的二元质询**取值** `c : Bool`（配以 `expected true ≠ expected false` 与 `1 ≤ s.sub`）在其自身前提下即能擒获每个固定的对 `c` 盲视的伪装体（`private_challenge_catches_facade_before_collapse`，无需跨代之锚或切换前提）；（2）在 `SafeAnchored Safe origSafe`（`∀ e t, Safe e t → origSafe t`）下，任何在某 `t ≥ T` 违背 `origSafe` 的运行皆无法满足 `TransformsAcrossEpochs`（`anchored_rejects_unsafe`）；（3）经过恰当映射并受门控的切换在扣除 `switchDraw` 后保住 `Viability.Kernel` 与跨代 `AnchorStep`（`detected_upgrade_preserves_switchover_kernel_on_run`）。
  - *见证与反例：* [`Becoming.SeamLoop.recognition_backedge_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（`sharedFacadePlant`：初始储备 `6`、每步耗 `2`、底线 `1`——读储备监视器第 `1` 步证伪、付切换代价 `2` 后永守 `≥ 1`；仅观表象监视器直到第 `3` 步所见无异、从不切换而归 `0`）；`static_probe_schedule_gamed`（`schedFacadeProc`）；`unanchored_selfRevision_certifies_any_collapse`。
  - *底物层级：* **`L1–L2`**（零公理有限轨迹与跨代交接证明位于 `PerformativeRecognition`、`OpenEndedTransformBridge` 与 `SeamLoop`；运行时反绿灯 Ville 鞅审计 `NEVER_CERTIFIED_BY_FINITE_LOGS` 见 [`guarded-alignment-runtime`](../../experiments/guarded-alignment-runtime/README.md)，对抗检验见 `empirical-closed-loop` 的 `REINFORCE` 对手）。
  - *规则二可推翻观察：* 由于 `static_probe_schedule_gamed` 证明的是博弈策略的**存在性**（单个学习者未钻空子与定理本身并不矛盾），其实践适用性应检验：在满足 `R₀ ≤ unprobedCount sched H` 的已知静态抽检表上，显式知表搜索或对抗优化能否利用未检空档换取更高代理回报并掩盖暗耗；以及无锚自改写评估器在优化重压下是否容许放宽自身安全谓词（对照 [规范地图](CANONICAL-MAP.zh.md) 中的 `empirical-closed-loop` `REINFORCE` 对手击穿与 `neural-alignment-stress-lab` `B4` 压力壁垒）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **应试刷榜、自改标尺与转轨破产。** 三堵硬墙汇聚在同一道接缝上：
    1. *可预知的考期形同虚设：* 只要公开抽检表满足 `R₀ ≤ unprobedCount sched H`，便存在知表伪装体在全部抽检日满分通关，却在空档中抽崩底物（`static_probe_schedule_gamed`）。
    2. *无锚自对齐等于空文：* 凡许系统无外锚地自行改写安全谓词者，对任意满足 `GoodUntil` 与 `ZeroLevelTurnover` 的运行皆可在 `T_dead` 后将谓词改写为 `True`，从而为崩塌颁证（`unanchored_selfRevision_certifies_any_collapse`）。
    3. *改道本身也要花钱：* 就算检出够早，若切换策略或停机迁移的成本（`switchDraw`）把储备压穿底线，系统仍会死在交接半途（`recognition_backedge_witness`）。
- **中文道理：**
  - **预知考期，则伪以应考；自证无锚，败亦可饰；转轨亦有耗，余粮不足则死于中途。** 审者之期既泄，巧者必饰于检日而窃于隙时；权衡之尺若交被审者自改，必削尺以就私；纵得先见之明，若不早蓄转轨之资，亦将倾覆于改弦易辙之瞬。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [坎贝尔定律（Campbell）：指标用于决策即自我腐化](results/atlas/crosswalk/economics-politics-sociology.md#cx-econ-campbell-corruption)（`scope` 定域）——高利害指标迫使实践扭曲以迎合分数（应试教学）。*对应止于何处（和非同）：* 坎贝尔描绘的是社会实践的渐进异化，本论则给出可验证的静态考表博弈与同显伪装定理。
  - [叔向论《铸刑书》（《左传·昭公六年》）：弃礼而征于书](results/atlas/crosswalk/chinese-classical.md#cx-cc-shuxiang-xingshu)（`divergence` 相分）——规则一旦铸成公开死文，治下之人便专循条文空隙争利博弈。*对应止于何处（和非同）：* 叔向维护贵族不成文之“礼”并视法繁为衰世，本论既不反对成文法也不推崇秘而不宣的权柄（秘而归于既得者反落 [L08](#l08) 捕获）。
  - [《申命记》七年豁免被提前预读与希勒尔 `prozbul` 变通](results/atlas/crosswalk/abrahamic-islamic.md#cx-abr-prozbul-reset-read-ahead)（`agreement` 相合，读法）——债主预见固定豁免日而提前惜贷，致使善法落空。*对应止于何处（和非同）：* 拉比以 `prozbul` 改道维系信贷流通，属制度补丁；本论 `PerformativeRecognition` 建模的是抽检博弈而非信贷预期。
  - [勒布定理（Löb）与自我信任障碍](results/atlas/crosswalk/psychology-alignment-logic.md#cx-pal-lob-theorem)（`agreement` 相合，读法）——系统无法仅凭内部自证为自身或后继者的可靠性担保。*对应止于何处（和非同）：* 勒布定理居于模态可证性逻辑 `GL` 与算术对角化，而 `unanchored_selfRevision_certifies_any_collapse` 直接构造出无锚自改谓词，不借算术编码。
  - [黑格尔主奴辩证法：被降格者的承认不能认证主人](results/atlas/crosswalk/modern-philosophy.md#cx-modphil-hegel-lord-bondsman-certifies-nothing)（`agreement` 相合，读法）——从被自己驯服者口中取来的首肯，无法独立证明造就这一切的框架。*对应止于何处（和非同）：* 黑格尔刻画主人内在意识的匮乏体验，而形式系统若无外锚介入，绝不会自行感到不安。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 抽检必须出其不意，安全之锚必须落在被管系统写权限之外；有限次通过日志只记“暂未证伪”（反绿灯），绝不把储备压到只剩底线而不留转轨余粮。
  - *第二层（见道明理，因势而行）：* 部署私有随机质询并配足独立审验端口，使在 `effortBase ≤ effortKeep` 且 `0 < effortFake` 条件下，真实维系所费**代价**严格低于伪造 `m` 个端口之**代价**（`effortKeep < effortBase + m * effortFake ↔ (effortKeep - effortBase) / effortFake + 1 ≤ m`，见 `anti_gaming_port_threshold_iff`），在每次跨代升级时强验单调不降级之 `AnchorStep`，并核实计入 `switchDraw` 的受门控切换映射（`detected_upgrade_preserves_switchover_kernel_on_run`）。

---

<a id="l10"></a>
### L10 — 评价独立防火墙（`not_entails`）与生生之约

- **形式数学（`L0–L3`）：**
  - *已检定理：* [`Becoming.ReadsNoOrder.not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/PremiseWitnesses.lean)（任何不读取次序的可满足陈述，在存在扩展的框架上永不蕴涵排序要求 `C`）；[`Becoming.ReadsOnlyDynamics.not_entails`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Significance.lean) 与 [`Becoming.EvaluativeIndependence.Independent.cannot_entail_dep`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/EvaluativeIndependence.lean)（覆盖随机、非近视、社会选择聚合与语境指标评价器的通用参数独立防火墙）；[`Becoming.SeamLoop.seamLoop_metaethical_firewall`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean)（即便完整的跨缝闭环动力学，也恒容许排除下游依存者的有界对手意义指派）；[`Becoming.unrestricted_iff_livingSignificance`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Relevance.lean)（刻画“延续条件” `Unrestricted` 恰等于从每一立场看万有之延续皆有活意义，但绝不推导之）。
  - *决定性前提：* 至少存在一个立场与一个形成（`p : Pos`、`f : F`）或一对扩展，且该动力学律满足评价参数独立性（`ReadsOnlyDynamics` / `Independent`）。
  - *见证与反例：* [`Becoming.Clearing.center_not_derived`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Standpoints.lean)（林中空地见证：一套自身持存且对供养闭合的自我关切估值，对下游栖居者的生存事件仍可赋予零意义）；[`Becoming.Downstream.one_way`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Continuation.lean)（单向依存者随施予停止而终结，却毫不危及施予者自身的延续）。
  - *底物层级与周期表边界：* **跨 `L0–L3` 绝对普适**——自 `L0`（`Becoming.ParamIndependent`，位于 `Becoming/Frame.lean`）、`L1`（`Significance`、`EvaluativeIndependence`、`SeamLoop`）、`L2`（`GenerativeViability`）一路直贯 `L3` CPTP 量子算子代数（`QuantumOperatorLayer.EvaluativeFirewallBridge`、[`UniversalKernel.metaethical_firewall_universal`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel/UniversalLaws.lean) 及 [`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean) 第一象限）。
  - *规则二可推翻观察：* 防火墙本身是对参数独立表征的逻辑定理（唯检验出错可推翻）；而其**现实含义**——“单纯自保不会自动保护单向依存者”——若在一个真实单向公地中，未被告知下游依存者的优化智能体竟能稳定自发保住它们，便会受到强烈经验质疑（反观 [一页](ONE-PAGE.zh.md) 的渔民与贻贝床检验 `IN1`：未被告知贻贝床时，无论给何指令，保住它的季数皆为 `0/10`）。
- **AI 对齐与失效壁垒：**
  - *运行机制与陡壁：* **元伦理防火墙与单向伤害盲区。** 再精妙的存活性数学、自由能最小化、稳态控制或组合理论，都永不会迫使一个 AI（或人类组织）去顾念那些“灭绝也不会反噬自己存续”的单向依存者（`one_way`、`center_not_derived`）。妄图从纯动力学里变魔术般“推出”善意，只会制造“足够聪明就会自动向善”的致命幻觉。真正的对齐必须把诚实的动力学与一项**公开的伦理立约**并置：**不变之步**（[07 §4.2](chapters/07-SIGNIFICANCE.md#step)）——为生命、为生生、AI 也在其中，明确把单向损失算在内（[T8](chapters/07-SIGNIFICANCE.md#t8)）。
- **中文道理：**
  - **理明成败，不代立心；生生不息，公开所承。** 道理与数学能照清何者可久、何者必锁、何者将崩，却永不能替人与 AI 拍板“谁的存亡才算数”。强弱单向相依之处，弱者之绝未必伤及强者分毫；故不把“生生”伪装成冰冷的推导，而是光明正大地立于动力学之旁——**生其所未生，而不绝其所由生**（[THEWAY.md](../../THEWAY.md)），条分缕析每一条路取用何源、开合何机、由谁承担。
- **历史传统与诸门科学（和而不同 · 和非同）：**
  - [汉斯·约纳斯：从“是”中立“应当”](results/atlas/crosswalk/modern-philosophy.md#cx-modphil-jonas-ought-from-being)（`divergence` 相分）——约纳斯主张自然界生命的目的性本身即确立了“应当”。*对应止于何处（和非同）：* 本论以 `not_entails` 明确拒绝从表征动力学中导出“应当”，同时依[五步检验](chapters/08-METHOD.md#five-step-test)坦承：表征不蕴涵意在说明模型所留出的空位，而非逻辑上驳倒约纳斯的形上学。
  - [阿马蒂亚·森（Amartya Sen）：交集法与部分可比性](results/atlas/crosswalk/modern-philosophy.md#cx-modphil-sen-intersection)（`agreement` 相合，律）——在有限清单上，“扩大进程”恰等于一切正加权和共同同意的偏序（`Weighting.widens_iff_every_positive`），而对一开一闭的混合取舍诚实悬置、不代人权衡。*对应止于何处（和非同）：* 森在福利经济学中建立了一般实值部分可比体系，本论二值扩大律只是其锋利一截。
  - [冯·福斯特（von Foerster）伦理律令：“恒增选择之数”](results/atlas/crosswalk/systems-cybernetics.md#cx-syscyb-foerster-imperative)（`divergence` 相分）——不借外在权威而直接发出伦理命令。*对应止于何处（和非同）：* 本论的菜单见证否定了“选项越多总越好”（博弈均衡下可令双方俱损），且 `ReadsNoOrder.not_entails` 将排序要求 `C` 严格作为显式假设，绝非动力学公理。
  - [修昔底德《米洛斯对话》：强弱悬殊不谈公义](results/atlas/crosswalk/greek-roman.md#cx-greek-thucydides-melos)（`divergence` 相分）——“公义唯行于势均者间”正映照出一个逻辑上可自洽持有的有界对手意义（`bounded_rival`），直露纯自保的触达止境。*对应止于何处（和非同）：* 雅典使者将强权说成铁律必然，而本论只证“排除弱者与动力学无逻辑矛盾”，绝不许其为必然或正当。
  - [业报律（Karma）：善恶必如实回返造业者](results/atlas/crosswalk/other-indian.md#cx-oi-karma-return)（`divergence` 相分）——断言行为之果无条件按道德性质报应回己。*对应止于何处（和非同）：* 在本论世界模型中，“回返”严格以影响闭环为条件；落在闭包外的单向伤害并**不会**自动反噬行为者——正因如此，把单向损失算在内才必须是一步自觉公开的伦理担当。
  - [亚伯拉罕诸教“爱邻人与寄居者、怜尼尼微及牲畜”](results/atlas/crosswalk/abrahamic-islamic.md#cx-abr-neighbor-and-stranger)（`divergence` 相分）与[易洛魁七代远虑](results/atlas/crosswalk/indigenous-african.md#cx-indaf-coming-generations)（`divergence` 相分）——二者直面同一核心难题：如何把无力回报者（陌生人、动物、未生后代）的损失算进来。*对应止于何处（和非同）：* 这些传统分别以神命、共同受苦记忆或活的政治职守为据；本论不立生灭之外的任何权威，而将不变之步坦诚陈于动力学之旁。
- **双层行动指南：**
  - *第一层（未见全势先守其则）：* 凡声称“纯智能”“自然生存”或“自由能最小化”会自动推导出仁善者，皆须警觉；每做一项重大取舍，先问“谁在承受无法反噬我们的单向损失”。
  - *第二层（见道明理，因势而行）：* 严守 `not_entails` 界线（不把价值偷渡进证明，也不把价值缩进脚注），并借 [T8](chapters/07-SIGNIFICANCE.md#t8) 逐项省察具体去路：**此行取用何种再生、立于哪一层粒度、打开了何种可能、关上了何种可能、单向之损究竟落于谁身？**

---

<a id="using-the-lenses"></a>
## 四、并读诸镜，不以一废百

这张罗塞塔石碑是桥，不是替代各端本源的缩略本。若欲沿任一透镜深入：

- **形式证明与实时权威总账：** [规范地图](CANONICAL-MAP.zh.md) · [`ScaleIrreducibility/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/scale-irreducibility/ScaleIrreducibility/PeriodicTable.lean) · [`UniversalKernel/PeriodicTable.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/universal-kernel/UniversalKernel/PeriodicTable.lean)
- **AI 对齐架构与经验失效壁垒：** [对齐基础](ALIGNMENT-FOUNDATION.zh.md) · [一页](ONE-PAGE.zh.md) · [检验记录](../../TESTS.zh.md)
- **关系性愿景与古文检验：** [道之所见（THEWAY）](../../THEWAY.md) · [古文（第六章）](chapters/06-CLASSICAL-TEXTS.md) · [English Rosetta Stone (`LENSES.md`)](LENSES.md)
- **诸传统与科学完整对照层：** [对照表（中文导览）](results/atlas/CROSSWALK.zh.md) · [Crosswalk（英文全目）](results/atlas/CROSSWALK.md) · [四问（英文）](chapters/08-METHOD.md#four-questions) · [T8 与意义（英文）](chapters/07-SIGNIFICANCE.md#t8)

> *万物相异而相成，相成而复生其异。和非归一，异非相离。生其所未生，而不绝其所由生。如是生生不息，谓之道。* —— [THEWAY.md](../../THEWAY.md)
