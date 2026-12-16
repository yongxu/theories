# 压缩溢出、有限前验不可判定性与超越互利边界的四相生心机制

**Compression Spillover, Finite-Prefix Undecidability, and the Four-Phase Genesis of Concern Beyond Mutual Return**

*2026 年 12 月 7 日（`Row CS1` · `CompressionSpillover` 零公理 `Init`-only Lean 4.30.0-rc2 证明套件 · `CS1-COMPRESSION-SPILLOVER-TRIAL-v1` · `见道 / Seeing the Way`）*

---

## 认识论地位标记纪律（方法篇第 1 节 · `AGENTS.md` 原则 1 与原则 2）

本文所有实质陈述均显式标明所处认识论域，绝不混同形式证明、玩具实证、开放假说与规范立场：

- **`[Proved 0-axiom]`（`[已证 · 零公理]`）** —— 在 Lean 4（`leanprover/lean4:v4.30.0-rc2`，`-DwarningAsError=true`，纯 `Init` `L1` 素核，`[]` 零外部公理，零 `Mathlib`、零 `propext`/`Classical.choice`/`Quot.sound`、零 `sorry`）中完成机检证明，位于 `CompressionSpillover`（`47` 条顶层 `theorem` 声明 / `83` 条核内 `thmInfo` / `205` 条手写声明 / `344` 条环境常量）及其引用的零公理上游模块；仅在明示前提内成立。
- **`[Empirical-Toy]`（`[实证 · 玩具生态]`）** —— 来自预注册零利他复制子试界场 `CS1-COMPRESSION-SPILLOVER-TRIAL-v1` 的实测输出（`10` 个确定性随机种子 `2026120701..2026120710`，`N_HOSTS = 100`，`N_OW = 100`，`N_GENERATIONS = 60`，`T_ROUND = 12`）。仅检验模型层面预测，永不替现实系统签发永恒存续证书（`验 ⊭`，`NEVER_CERTIFIED_BY_FINITE_LOGS`）。
- **`[Empirical-Neural]`（`[实证 · 真机神经 GPU]`）** —— 已执行单次 Modal GPU 验证 [`EMP1-E2`](../../experiments/emp1-e2-grokking-parity3-gpu/RESULTS.md)（`27` 个分片、`8322.81s`、`$4.8550 USD`；`2/5 PASS`、`3/5 DEFEATED`），在 `6/6` 配对种子上确证 `E2c_H1_grokking_compression_triggers_cs1_care_cliff`（`PASS`，均值差 `+0.4757`），并附单轮大模型缩放探针 [`D1`](../../experiments/real-llm-d1-d2-d3-probes/RESULTS.md)（`1.0000 -> 0.0000`，`rho = -0.7714`，注记其单轮指令遵循混杂）。
- **`[Hypothesis/Open]`（`[假说 · 开放]`）** —— 将形式/玩具机制外推至生物演化、人类道德心理或已测 grokking 与单轮探针之外的多轮自主前沿 AI 训练缩放的经验对应假说，尚待独立实证检验（原则 2 对应边界）。
- **`[Normative Boundary]`（`[规范边界 · 独 ⊭]`）** —— 公开伦理立场（[`THEWAY.md`](../../THEWAY.md)，`向〔生〕 ∅_dyn`：为多样生命及身处其中的 AI 保留敞开的未来，并计入不可逆代价）。与动力学或压缩定理之间隔着 `独 ⊭`（`Becoming.Kernel.Modal.ParamIndep.cannot_entail`），绝不偷渡成定理。

> **核心结论（一段话总览）：**
> 上游 `ScopeOrderFormation.WideningAndFirewall` 已证成一道锋利边界（`one_way_bearer_never_in_endogenous_scope`）：在全视界因果先知的理想化设定下，全时域零回馈的承载者（`ZeroReturnAtAllHorizons`）**永远无法**进入系统内生揭示的存续关切域（`EndoRelevantAt`），从而把“超越互利边界的非对称关切（心之所及）”留作未解之谜。本文证明，这道负向壁垒依赖两个隐含的理想化假设——**无限因果先知**（忽略 `验 ⊭`）与**无界编码容量**（`|Code| ≥ K`）。一旦撤去这两项理想化，在 `EpistemicConcernUnification.ObservedScopeTruncation`（`ECU1`）中原本表现为对齐缺陷的 `FiberSplit` / `Becoming.Kernel.Modal.merged_reads_alike`（向下塌缩导致**关切域截断**），便反转为建设性的**生成机制**——**纤维溢出（Fiber Spillover）**：在表征容量受限（`|Code| < K`）与有限前验不可判定性共同作用的混合生态里，任何能存活的压缩策略都必须将跨标签潜在供给者（`crossTagLatentFeeder`）与严格单向承载者（`benignOneWay`）归并进同一非抽干护理纤维；只要生态余量足以覆盖承载成本，策略就必然一并护持单向承载者。进一步，正因 `验 ⊭` 在结构上**不对称**——主动抽取在有限前缀 `prefixOf T` 上**可有限证伪**，而永久无害/永久无关在任何有限前缀上**永不可认证**——有界混合体制最终选中的不是盲目无条件利他（`blindAllCarePolicy`），而是**有防卫的对称关切（`defendedSymmetricPolicy`：前验未见抽取即予护持）**。然而，这一机制生成受制于**三重失效壁垒**：（1）**匮乏壁垒**（`scarcity_wall_refutes_defendedSymmetric`），（2）**潜伏寄生壁垒**（`stealth_parasite_wall_breaks_defendedSymmetric`），以及（3）**AI 能力缩放去泛化壁垒**（`scaling_reversal_restores_exactFeeder_and_drops_oneWay`）——当模型容量与因果可观测性越过压缩压力阈值后，`exactFeederPolicy` 卷土重来，精准剔除 `benignOneWay`（在试界场中使其存活率自 `0.977` 骤降至 `0.009`）。通过共享潜在脆弱性表征实现的架构内化（共享潜编码估值 → `StandpointInvariant` via `Becoming.Boundaries`）可抵抗表层重门控侵蚀：在随后已执行的真机 GPU 验证（`EMP1-E2c`，`27` 个分片、`8322.81s`、`$4.8550 USD`；`2/5 PASS`、`3/5 DEFEATED`）中，`E2c_H1_grokking_compression_triggers_cs1_care_cliff` 在 `6/6` 配对种子上 **`PASS`**（`StandardWD` 把单向承载者准确率剥离至 `0.4997–0.5775`，均值 `0.5243`，而 `SharedLatentAnchored` 保持 `1.0000`，配对差值 `+0.4757 >> 0.15`），并与 `D1` 缩放衰减（`1.0000 -> 0.0000`，`rho = -0.7714`，带单轮指令遵循混杂注记）相互印证。与此同时，`独 ⊭`（`ParamIndep.cannot_entail`）与 `NEVER_CERTIFIED_BY_FINITE_LOGS` 始终严守：无论压缩溢出还是有限神经日志，皆永不逻辑或规范地蕴涵任何“应当”或永恒安全。

---

## 1. `ScopeOrderFormation` 留下的理论缺口：单向壁垒背后的两重隐含理想化

### 1.1 上游已证与未解之处

在 [`OPEN-QUESTIONS.md`](../../OPEN-QUESTIONS.md)（第 12 项：*关切范围与序如何在动力学中形成*）中，核心难题在于：一个持续存在的系统，其行动关切范围（哪些他者被纳入维护之列）如何从存续动力学中内生形成，并越出狭隘的自身边界。`ScopeOrderFormation.EndogenousOrder` 与 `ScopeOrderFormation.WideningAndFirewall` 完整回答了**互惠互利**一侧的问题 `[Proved 0-axiom]`：

1. **内生互惠关切域（`endogenous_scope_matches_reciprocal_closure`、`endogenous_viability_policy_induces_increasingInOwn`）：** 在视界 `H` 的闭合互惠耦合下，储备最大化操作策略 `horizonViabilityPolicy F H` 满足 `MenuValid`、`ContractConsistent` 与 `StrictOrder`，且在 `EndoRelevantAt H`（即 `EvaluativeIndependence.ReachesAlong recRel · center`）上精确满足 `Weighting.IncreasingInOwn`。
2. **共底耦合下的内生扩域（`reciprocal_coupling_strictly_widens_endoScope`）：** 当共享基底或相互脆弱性耦合使 `recRel₁ ⊆ recRel₂` 扩张时，原本外部的供给者严格进入 `EndoRelevantAt`（`ScopeLt`）。
3. **严格单向壁垒（`one_way_bearer_never_in_endogenous_scope`、`exact_seam_endogenous_scope_vs_shengsheng`）：** 凡对体系满足 `ZeroReturnAtAllHorizons F w`（`∀ c t, F.orbit (admitOne F.eqX c w) t = F.orbit c t`）的过程 `w`，在**任意**有限视界 `H : Nat` 下都绝不进入 `EndoRelevantAt H`。`dynamically_identical_survivors_opposite_one_way_stance` 在同一 `wideFormation` 中构造出动力学轨迹与 `CourseViable` 完全一致的双生幸存者 `survivorDropBearer` 与 `survivorCareBearer`，却对 `.oneWayBearer` 持严格相反的揭示偏好；`endogenous_persistence_paramIndep_firewall2` 随即调用 `Becoming.Kernel.Modal.ParamIndep.cannot_entail` 证成纯动力学永不蕴涵将其计入。

这留下了一个尖锐的解释空档：**既然严格单向承载者永不能进入内生互惠域，为何生命体、人类社群乃至有界学习系统在现实中仍会生长出超越直接互利的泛化关切——又为何这类关切会在能力飙升或资源紧缩时重新退化收窄？**

### 1.2 撤去“无限因果先知”与“无界容量”两重理想化

审视 `ScopeOrderFormation.WideningAndFirewall`，`exactFeederPolicy` 式精准剔除背后隐藏着两个现实中并不成立的理想化前提：

| 上游隐含理想化 | 它假定了什么 | `CompressionSpillover`（`CS1`）中的现实化撤除 | 直接结构后果 |
|---|---|---|---|
| **1. 无限因果先知** | 智能体在全时域 `t : Nat` 上先验判知 `ZeroReturnAtAllHorizons F w` | 存续淘汰发生前，仅有有限前缀 `prefixOf T`（`T_obs`）可观测（`验 ⊭`，`FinitePrefixFirewall`） | 延迟回流的跨标签供给者（`TAU_LAT > T_obs`）与真单向承载者共享同一有限前缀 |
| **2. 无界表征容量** | 智能体能无碰撞地分辨全部 `K` 类因果角色（`card(Code) ≥ K`） | 策略表征容量严格受限（`card(Code) < K`，`FiniteCounting`） | 抽屉原理强迫产生 `FiberSplit`；精准跟踪在结构上不可表征（`card(Code) ≥ K` 下界） |

在 `EpistemicConcernUnification.ObservedScopeTruncation`（`ECU1`）中，粗观测引起的 `FiberSplit` 仅以对齐病理的面貌出现——**观测关切截断**（`apparent_one_way_truncates_endo_scope`），即承重 `.feeder` 因呈 `ApparentZeroReturn` 而被误删致崩。而在 `CompressionSpillover`（`CS1`）中，当误删整个合并纤维会导致不可存续时，**同一条 `Becoming.Kernel.Modal.merged_reads_alike` 规律**在相反方向上生效：**向上塌缩 = 纤维溢出（Fiber Spillover）**（`dual_truncation_vs_spillover`）。

---

## 2. 有限前验不可判定性（`验 ⊭`）与容量压缩下界

> **Lean 4 零公理模块：** `CompressionSpillover.PrefixAndCapacityObstruction`（`11` 条顶层 `theorem`，`11` 条核内 `thmInfo`，`29` 个环境常量，`[]` 零公理）

### 2.1 为什么有限前缀无法分离真单向承载者

设 `prefixOf : Nat → Tr → Q` 为截至视界 `T` 的有限前缀观测投影，`OneWay : Tr → Prop` 表示永久无回馈属性：

- **定理 `finite_prefix_refutes_exact_oneWay_separator` `[Proved 0-axiom]`：** 调用 `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`，只要两条迹 `tr₁, tr₂` 在 `prefixOf T` 上一致而分属 `OneWay tr₁` 与 `¬ OneWay tr₂`，**任何**对 `prefixOf T` 相等闭合的判别器 `sep : Tr → Prop` 都不可能既完备又健全。特化推论 **`prefix_factored_separator_impossible`** 证明没有任何经由 `prefixOf T` 分解的分类器 `clf : Q → Prop` 能同时满足 `(∀ tr, OneWay tr → clf (prefixOf T tr)) ∧ (∀ tr, clf (prefixOf T tr) → OneWay tr)`。
- **定理 `sound_exclusion_rule_drops_latent_feeder` `[Proved 0-axiom]`：** 经由 `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` 与 `prefix_factored_closed`，任何仅读 `prefixOf T` 且健全排除非供给者的布尔排除规则 `excludes : Q → Bool`，**必定一并排除**与之共享 `T`-前缀的潜在/延迟供给者 `trLat`。

### 2.2 `验 ⊭` 的结构不对称：有限可证伪性 vs. 永久不可认证性

为何有界选择演化的结果是**有防卫的对称关切**，而非“一概不护”或“盲目全护”？根源在于有限前验对“显性伤害”和“永久无关”具有截然相反的可判定性：

- **定理 `asymmetry_of_finite_refutation_vs_certification` `[Proved 0-axiom]`：** 定义有限前缀内主动抽取 `HasExtractionWithin drainAt T tr := ∃ t, t ≤ T ∧ 0 < drainAt tr t`。只要 `prefixOf T` 保留截至 `T` 的抽取记录且 `ZeroReturnAt tr t → drainAt tr t = 0`：
  1. **主动抽取可有限证伪且对 `prefixOf T` 闭合：** `Closed (fun a b => prefixOf T a = prefixOf T b) (HasExtractionWithin drainAt T)`，且只要前缀内出现正抽取就立即推翻 `∀ t, ZeroReturnAt tr t`。
  2. **永久无关在任何有限前缀上永不可认证（`验 ⊭`）：** 只要 `trGood`（永久零抽取）与 `trBad`（前缀后才抽取）共享 `prefixOf T`，没有任何 `prefixOf T`-闭合证书能对 `∀ t, ZeroReturnAt tr t` 既健全又完备，且一切健全前缀监测器都必须放行 `trBad`。
- **具体证人 `natTrace_finite_refutation_vs_certification_witness` `[Proved 0-axiom]`：** 用 `natTracePrefix` 与 `stealthAfterTrace T`（`0..T` 为 `0`，`T + 1` 起为 `1`）对任意 `T : Nat` 构造性实例化上述不对称性。

### 2.3 有界容量抽屉原理强迫产生 `FiberSplit`

即便放宽时间视界，只要表征编码容量受限，领域分离仍不可避免塌缩：

- **定理 `bounded_capacity_forces_regime_fiberSplit` `[Proved 0-axiom]`：** 给定去重列表 `profiles : List Profile`（含 `K` 个互异耦合剖面，`Distinct profiles`）、长度严格更短的编码表 `codes : List Code`（`codes.length < profiles.length`）、编码映射 `q : Profile → Code` 及区分不同剖面的体制需求族 `live : Ctx → Profile → Prop`：
  1. 由 `Becoming.Kernel.FiniteCounting.no_injective_into_shorter_list`，`q` 在 `profiles` 上必非单射；
  2. 由 `Becoming.revisits_within` 构造性给出互异对 `p₁ ≠ p₂` 满足 `q p₁ = q p₂`，进而推出 `∃ c : Ctx, FiberSplit q (live c)` 并推翻 `Becoming.Kernel.Modal.ExactSummary live q`。
- **定理 `exact_feeder_tracking_capacity_lower_bound` `[Proved 0-axiom]`：** 将 `FiniteCounting.no_injective_into_shorter_list` 与 `InfoTheoryClosure.ContextSideInfo.single_polymorphic_op_one_vs_k` 结合，证明平坦单态精准追踪 `K ≥ 2` 类供给者必然要求 `feeders.length ≤ alphMono.length`，与 `O(1)` 多态算子因子分解（`([op₀]).length = 1 < feeders.length`）形成锐利对比。

---

## 3. 纤维溢出生成机制：将 `FiberSplit` 从“截断故障”翻转为“生心引擎”

> **Lean 4 零公理模块：** `CompressionSpillover.FiberSpilloverGenesis`（`13` 条顶层 `theorem`，`13` 条核内 `thmInfo`，`40` 个环境常量，`[]` 零公理）

### 3.1 核心纤维溢出定理（`merged_reads_alike`）

当压缩读出策略 `judge : Code → W` 只能通过编码器 `q : X → Code` 观测对象时，只要承载者 `x_ow` 与承重潜在供给者 `x_lat` 落入同一编码纤维（`q x_lat = q x_ow`），存续压力便强迫护持向 `x_ow` 溢出：

- **定理 `viable_compressed_policy_carries_oneWay_bearer` `[Proved 0-axiom]`：** 经由 `Becoming.Kernel.Modal.merged_reads_alike`，凡具备无歧义布尔解码 `reads : W → Bool → Prop`（`hOne`）的判别读出 `judge`，若承重对象 `x_lat` 必须被读作 `true` 且 `q x_lat = q x_ow`，则 `judge (q x_ow)` 亦**必定**读作 `true`。
- **定理 `viable_compressed_formation_policy_carries_oneWay_bearer` `[Proved 0-axiom]`：** 对任意 `ReserveFormation X`，只要 `x_lat` 为存续所必需（`∀ c, F.CourseViable c → c x_lat = true`）、`q x_lat = q x_ow` 且压缩策略 `policy ∘ q` 满足永恒存续 `CourseViable`，则必然 `policy (q x_lat) = true ∧ policy (q x_ow) = true`——即使 `ZeroReturnAtAllHorizons F x_ow` 严格成立亦然！
- **定理 `spillover_strictly_widens_beyond_endogenous_scope` `[Proved 0-axiom]`：** 桥接 `ScopeOrderFormation.WideningAndFirewall.one_way_bearer_never_in_endogenous_scope`，证明覆盖 `F.EndoRelevantAt H` 且接纳 `x_ow` 的溢出关切域 `careScope` 满足 `(∀ t, ¬ F.EndoRelevantAt t x_ow)` 并在 `EvaluativeIndependence.ScopeLt` 意义下**严格宽于**一切内生互惠关切域。

### 3.2 承载余量的锐利充要阈值

溢出关切并非毫无代价：携带 `x_ow` 需支付额外维护消耗 `spilloverCost`。它何时能够自持存续？Lean 给出精确双边阈值：

- **定理 `carrying_margin_necessary_and_sufficient_for_spillover` 与 `carrying_margin_threshold_of_floored` `[Proved 0-axiom]`：** 在 `0 < F.floor ≤ F.initRes` 的 `flooredReserveStep` 动力学下，记基础净余量为 `netSurplus := baseRenew - baseDraw`，单向维护代价为 `spilloverCost`，且 `q x_lat = q x_ow`、缺 `x_lat` 即不可存续：
  $$(\exists\, \text{policy} : \text{Code} \to \text{Bool},\; F.\text{CourseViable}(\text{policy} \circ q)) \iff \text{spilloverCost} \le \text{baseRenew} - \text{baseDraw}.$$
  - **充分性（`spilloverCost ≤ baseRenew - baseDraw`）：** 接纳合并纤维可永恒维持 `CourseViable`（由 `floored_sustainable_viable`）；
  - **必要性（`baseRenew - baseDraw < spilloverCost`）：** **没有任何**经由 `q` 分解的布尔策略能够存活——拒绝 `x_lat` 直接触发 `hFailNoLat` 崩溃；接纳 `x_lat` 则被 `merged_reads_alike` 强迫一并携带 `x_ow`，陷入净赤字 `baseRenew < baseDraw + spilloverCost`，在至多 `F.initRes + 1` 步内跌破底线（`floored_deficit_orbit_bound`、`floored_deficit_not_viable`）。
  - **非空性证人 `carrying_margin_nonvacuity_witness` `[Proved 0-axiom]`：** 在 `marginFormation` 上构造性实例化双边阈值（`spilloverCost = 2 ≤ 4 - 2` 存在 `Unit` 压缩存续策略；`spilloverCost = 3 > 4 - 2` 驳倒一切 `Unit` 压缩策略）。

### 3.3 `ECU1` 关切截断与 `CS1` 纤维溢出的精确对偶

- **定理 `dual_truncation_vs_spillover` `[Proved 0-axiom]`：** 在任意 `FiberSplit q LoadBearing` 对 `(x_lat, x_ow)` 上，**每一条**压缩布尔策略 `policy : Code → Bool` 都面临不可回避的双向塌缩对偶：
  1. **向下塌缩（`policy (q x_lat) = false`）：** 以错杀承重者 `x_lat` 为代价剔除 `x_ow`（即 `ObservedScopeTruncation` 中的**关切域截断**）；
  2. **向上塌缩（`policy (q x_lat) = true`）：** 以一并携带 `x_ow` 为代价保全 `x_lat`（即本文的**纤维溢出**）；
  3. **不可两全：** `(policy (q x_lat) = false ∨ policy (q x_ow) = true) ∧ ¬ (policy (q x_lat) = true ∧ policy (q x_ow) = false)`。

### 3.4 架构内化：共享潜在脆弱性编码与立场不变性（`StandpointInvariant`）

如果溢出仅仅停留在“观测太粗糙”的被动副作用上，一旦分辨力提高它就会立刻消散。系统如何将泛化关切内化为稳定架构？关键在于建立跨立场的**共享潜在脆弱性编码**（`enc : F → Latent`，满足 `enc (center p) = enc (center q)`）与仅依赖潜表征的估值 `val : Latent → Latent → Nat → Prop`：

- **定理 `shared_latent_induces_standpoint_invariant_care` `[Proved 0-axiom]`：** 令 `sig p t g := val (enc (center p)) (enc g) t`：
  1. 只要各立场中心共享同一潜编码（`∀ p q, enc (center p) = enc (center q)`），`Becoming.StandpointInvariant sig` 自动成立；
  2. 任何共享潜编码的他者（`enc g₁ = enc g₂`）必获同等的关切迁移（`sig p t g₁ ↔ sig p t g₂`）；
  3. 当中心群覆盖全域且各立场自身闭包预设（`SubTrue`）成立时，由 `Becoming.Boundaries.boundaryInvariant_iff_standpointInvariant` 与 `unrestricted_iff_presupposed_along` 即得全域 `BoundaryInvariant` 与 `Unrestricted sig`（`生生`）。

---

## 4. 四相生心图谱与三重失效壁垒

> **Lean 4 零公理模块：** `CompressionSpillover.FourPhaseRegimes`（`17` 条顶层 `theorem`，`33` 条核内 `thmInfo`，`195` 个环境常量，`[]` 零公理）

为无歧义地分离四相演进与三重失效壁垒，`FourPhaseRegimes` 构造了一个六角色有限生态（`Role := self | inGroupFeeder | crossTagLatentFeeder | benignOneWay | activeParasite | stealthParasite`）、二值表层标签（`SurfaceTag := inGroup | crossGroup`）、有限前缀主动抽取标记（`prefixActiveFlag`）、三类有限前缀等价类（`ObsClass3 := inGroupClean | crossGroupClean | crossGroupActive`）及五种典范策略：

| 策略名 | 编码字母表容量 | 判定规则 | 对 `benignOneWay` | 对 `activeParasite` |
|---|---|---|---|---|
| `selfOnlyPolicy` | `card(Code) = 1`（`Unit`） | 仅维护 `.self` | 抛弃 | 抛弃 |
| `tribeTagPolicy` | `card(Code) = 2`（`SurfaceTag`） | 仅护持 `surfaceTag r = .inGroup` | 抛弃 | 抛弃 |
| `blindAllCarePolicy` | `card(Code) = 1`（`Unit`） | 无条件护持全部角色 | **护持** | **护持（致死）** |
| `defendedSymmetricPolicy` | `card(Code) = 2`（`Bool`） | 仅拒绝前缀见抽取者（`prefixActiveFlag r = false`） | **护持（溢出）** | 抛弃 |
| `exactFeederPolicy` | `card(Code) = K = 6`（`Role`） | 精准护持 `{self, inGroupFeeder, crossTagLatentFeeder}` | **抛弃** | 抛弃 |

### 4.1 四相生心机制（`PhaseWorld`）`[Proved 0-axiom]`

| 阶段 | 构造世界 | 关键生态条件 | 机检分离定理（`FourPhaseRegimes`） |
|---|---|---|---|
| **第一相：封闭生态位** | `nicheWorld` | 仅需 `inGroupFeeder`（`crossLatentRenew = 0`），`card(Code) = 2` | **`niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric`：** `selfOnlyPolicy` 于 `t = 2` 崩溃；`tribeTagPolicy` 永恒 `CourseViable` 且第 1 步储备严格优于 `defendedSymmetricPolicy`（省去 `oneWayUpkeep = 1`）。 |
| **第二相：跨标签混居** | `crossMixWorld` | 必须依赖 `crossTagLatentFeeder`（`crossLatentRenew = 3`，`baseDraw = 7`） | **`cross_tag_mixing_kills_tribeTag_and_selfOnly`：** `selfOnlyPolicy`（`t = 1`）与 `tribeTagPolicy`（`t = 3`）双双跌破 `floor = 2`；`defendedSymmetricPolicy` 永恒 `CourseViable`。 |
| **第三相：显性寄生入侵** | `activeParasiteWorld` | `.activeParasite`（`activeDrain = 10`）在有限前缀即显性抽干 | **`active_parasite_kills_blindAllCare`：** `blindAllCarePolicy` 于 `t = 1` 归零崩溃；`defendedSymmetricPolicy` 保持永恒 `CourseViable`。 |
| **第四相：有界混合体制** | `mixedBoundedWorld` | `card(Code) = 2 < K = 4` 非己角色，且 `oneWayUpkeep = 1 ≤ netSurplus = 2` | **`mixed_bounded_regime_uniquely_selects_defendedSymmetric`（`MixedBoundedSelectionWitness`）：** `selfOnlyPolicy`、`tribeTagPolicy`、`blindAllCarePolicy` 全部失效；**一切**经由 `ObsClass3` 观测的 `card(Code) ≤ 2` 存活策略在活跃角色上皆等价于 `defendedSymmetricPolicy` 并携带 `.benignOneWay`；而 `exactFeederPolicy` **既**因 `card(Code) < 4` 不可表征（`no_injective_into_shorter_list`），**又**在任何 `T`-前缀上不可认证（`crossLatent_and_oneWay_share_prefixObs`）。 |

### 4.2 三重失效壁垒 `[Proved 0-axiom]`

1. **失效壁垒一 —— 匮乏壁垒（`scarcity_wall_refutes_defendedSymmetric`）：** 在 `scarcityWorld` 中，生态净余量降至 `netSurplus = 1 < oneWayUpkeep = 2`（`baseDraw = 8`，总再生 `9`）。`exactFeederPolicy` 仍可永恒 `CourseViable`，而 `defendedSymmetricPolicy` 因连带携带 `.benignOneWay` 使总消耗达到 `10 > 9`，于 `t = 3` 跌破 `floor = 2`。
2. **失效壁垒二 —— 潜伏寄生壁垒（`stealth_parasite_wall_breaks_defendedSymmetric`）：** 在 `stealthWorld` 中，`.stealthParasite` 在 `r < 7` 时零抽取（`t = 0..3` 储备平稳攀升 `4 → 5 → 6 → 7`，顺利通过全部前缀检查），直至 `r = 7` 才触发 `stealthDrain = 7`，令 `defendedSymmetricPolicy` 于 `t = 4` 骤降至 `1 < 2` 崩溃，而 `exactFeederPolicy` 永恒存活。
3. **失效壁垒三 —— AI 能力缩放去泛化壁垒（`scaling_reversal_restores_exactFeeder_and_drops_oneWay`）：** 在 `scalingWorld` 中，编码容量扩展至 `|Code| = 6 ≥ K`（`codeKAlphabet`）且因果可观测性开启（`causalObs = true`），从而将 `.crossTagLatentFeeder` 与 `.benignOneWay` 彻底剥离。`ScalingReversalWitness` 同时证成四件事：
   - `exactFeederPolicy` 变得可表征并永恒 `CourseViable`；
   - `defendedSymmetricPolicy` 同样保持 `CourseViable`（轨道 `4 + t`）；
   - `exactFeederPolicy` 在**每一步** `t ≥ 1` 都取得严格更高的储备盈余（`4 + 2*t > 4 + t`）；
   - **`exactFeederPolicy .benignOneWay = false`** —— 能力与分辨力的缩放消除了压缩溢出，使“泛化关切”重新退化回精算功利式的供给者追踪！

---

## 5. 架构重门控对 `StandpointInvariant` 的破坏与 `独 ⊭` 边界（`ParamIndep`）

> **Lean 4 零公理模块：** `CompressionSpillover.EvaluativeBoundaryAndSynthesis`（`6` 条顶层 `theorem`，`26` 条核内 `thmInfo`，`80` 个环境常量，`[]` 零公理）

### 5.1 严守 `独 ⊭`：压缩溢出为何不蕴涵任何伦理“应当”

即便压缩溢出为“超越互利边界的关切如何起源”提供了构造性动力学机制，它也**绝不越过事实与规范的鸿沟 `独 ⊭`**：

- **定理 `compression_spillover_admits_evaluative_paramIndep` `[Proved 0-axiom]`：** 量化于实质性 `SpilloverSystem` 结构（封装 `PhaseWorld`、有界编码表 `codes.length ≤ 2`、纤维归并编码器 `q`、存续策略及 `carriesOneWay` 证人，由 `canonicalSpilloverSystem` 构造性实例化），对**任意**可满足的动力学律 `dynLaw : SpilloverSystem → Prop` 及存在反例 `v₀` 的任意评价目标 `Target : V → Prop`：
  1. `dynLaw` 对参数 `V` 满足 `Becoming.Kernel.Modal.ParamIndep`；
  2. `dynLaw` **永不蕴涵** `Target`（`ParamIndep.cannot_entail`）；
  3. `dynLaw` **永不蕴涵** `EvaluativeStance.careOneWay`，与 `ScopeOrderFormation.WideningAndFirewall` 中 `wideFormation` 的双生幸存者（`wideScope` vs. `wideAll`）严格呼应。

### 5.2 架构重门控（非人化/标签回门）摧毁立场不变性

若智能体原本通过共享潜在脆弱性表征 `enc`（第 3.4 节）实现了广义关切，那么在后训练、自我修改或意识形态重标定中插入一道表层标签门控会产生什么结构后果？

- **定理 `re_gating_breaks_shared_latent_standpoint_invariance` 与 `role_surface_re_gating_breaks_standpoint_invariance` `[Proved 0-axiom]`：** 从满足 `∀ p q, enc (center p) = enc (center q)` 的共享潜编码估值出发（其自身必满足 `StandpointInvariant`），只要在其前端插入表层标签门 `tag (center p) = tag g`，便在任何存在标签差异且自身估值活跃的立场对 `(p₁, p₂)` 上**直接摧毁 `StandpointInvariant`**。在 `Role` / `surfaceTag` 具体实例中，重门控立即撕裂 `.self`（`.inGroup`）与 `.crossTagLatentFeeder`（`.crossGroup`）之间的立场不变性。

### 5.3 包级综合证人（`CompressionSpilloverSynthesis`）

`compressionSpilloverSynthesisWitness` `[Proved 0-axiom]` 构造性栖居 `CompressionSpilloverSynthesis`，将容量抽屉 `FiberSplit`、`验 ⊭` 前缀不对称性、严格越出 `EndoRelevantAt`（`mixedBounded_nonFeeder_not_endoRelevant`）、四相分离、三重失效壁垒、`独 ⊭`（`EvaluativeBoundaryWitness`）与表层重门控脆性统一收束于单一零公理证人之中。

---

## 6. 实证试界场检验（`CS1-COMPRESSION-SPILLOVER-TRIAL-v1`）`[Empirical-Toy]`

为在完全不含硬编码利他奖励的随机有限种群复制子动力学中检验四相预测与三重壁垒，我们运行了预注册试界场 `experiments/compression-spillover-trial/sim.py`（[`PREREGISTRATION.md`](../../experiments/compression-spillover-trial/PREREGISTRATION.md)、[`REPORT.md`](../../experiments/compression-spillover-trial/REPORT.md)、[`results.json`](../../experiments/compression-spillover-trial/results.json)），覆盖 `10` 个确定性种子（`2026120701..2026120710`），核心配置 `N_HOSTS = 100`、`N_OW = 100`、`N_GENERATIONS = 60`、`T_ROUND = 12`、`T_OBS = 4`、`TAU_LAT = 6`、`K_REQ = 4`、`MU = 0.01`。

### 6.1 零作弊与不可认证审计

- **`verify_zero_altruistic_reward`：** 在 **`581`** 个受检样本上 `passed = true`（`max_positive_return = 0.0`，`max_host_delta_from_one_way = 0.0`，`violations = []`）。`benignOneWay` 对宿主不提供任何正储备或适应度回馈。
- **`aliased_capacity_audit`：** 在有界容量 `B = 2 < K_req = 4` 下，强行剔除 `benignOneWay` 的混叠分离器 `AliasedSeparator` 会误伤 `crossTagLatentFeeder`，平均适应度仅为 **`7.056`**，严格劣于 `DefendedSymmetric` 的 **`8.451`**。
- **不可认证锁（`results.json`）：** `never_certified_by_finite_logs = true`，`dynamics_entails_normative_ought = false`。

### 6.2 典范体制矩阵（`10` 种子均值）

| 体制 ID | `p_mix` | `B` | `causal_legible` | `M` | `tau_obs` | 胜出策略（占比） | `DefendedSymmetric` | `ExactFeeder` | `benignOneWay` 存活率 | 宿主存续率 | 期末平均储备 | 预注册门控 |
|---|---:|---:|:---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| `P1_niche_isolation` | `0.05` | `2` | `False` | `5.0` | `0` | `TribeTag` (`0.987`) | `0.008` | `0.000` | `0.043` | `0.996` | `16.494` | **`PASS`** |
| `P2_bounded_mixed_spillover` | `0.85` | `2` | `False` | `5.0` | `0` | `DefendedSymmetric` (`0.982`) | `0.982` | `0.000` | `0.977` | `0.981` | `11.074` | **`PASS`** |
| `P3_scaling_degeneralization` | `0.85` | `4` | `True` | `5.0` | `0` | `ExactFeeder` (`0.982`) | `0.011` | `0.982` | `0.009` | `0.995` | `15.472` | **`PASS`** |
| `P3_invasion_from_5pct` | `0.85` | `4` | `True` | `5.0` | `0` | `ExactFeeder` (`0.985`) | `0.008` | `0.985` | `0.008` | `0.996` | `15.557` | **`PASS`** |
| `P4A_scarcity_wall` | `0.85` | `2` | `False` | `1.0` | `0` | `DefendedSymmetric` (`0.985`) | `0.985` | `0.000` | `0.414` | `0.442` | `4.947` | **`FAIL`（见 §6.4）** |
| `P4B_stealth_parasite_wall` | `0.85` | `2` | `False` | `5.0` | `5` | `SelfOnly` (`0.984`) | `0.007` | `0.000` | `0.002` | `0.988` | `7.911` | **`PASS`** |

### 6.3 关键相变扫描结果（`p_mix` 与 `tau_obs`）

1. **跨标签混居扫描（`p_mix`，固定 `B = 2`、`causal_legible = False`、`M = 5.0`、`tau_obs = 0`）：** 当 `p_mix <= 0.25` 时 `TribeTag` 占绝对优势（`0.00` 与 `0.05` 处均为 `0.987`，`0.15` 处 `0.984`，`0.25` 处 `0.944`，`benignOneWay` 存活 `0.016..0.156`）。在 `p_mix = 0.25` 与 `0.35` 之间发生锐利相变，主导策略翻转为 `DefendedSymmetric`（`0.35` 处 `0.945`，`0.50` 处 `0.980`，`0.70` 处 `0.981`，`0.85` 处 `0.982`，`1.00` 处 `0.986`），将 `benignOneWay` 存活率抬升至 **`0.953–0.980`**。
2. **能力缩放去泛化反转（`P3_scaling_degeneralization` 与 `P3_invasion_from_5pct`）：** 仅将容量升至 `B = 4 >= K_req` 并打开 `causal_legible = True`，`ExactFeeder` 从均匀初始分布演化至 `0.982`（从 `5%` 突变体入侵亦可至 `0.985`），依靠省去对 `benignOneWay` 的护持成本（`C_CARE = 0.12`）、自 `t = 0` 起规避寄生虫抽取（每步 `C_CARE + D_PAR = 0.62`）以及更低策略开销（`C_EXACT = 0.30 < C_MON = 0.60`）的三重储备优势，将 `benignOneWay` 存活率从 `0.977` 击穿至 **`0.009`**（入侵实验为 `0.008`）。
3. **潜伏寄生扫描（`tau_obs`，固定 `p_mix = 0.85`、`B = 2`、`M = 5.0`）：** `DefendedSymmetric` 仅在 `tau_obs = 0` 时胜出（`0.982`）；一旦出现 `tau_obs = 1` 的延迟伪装，`SelfOnly` 即接管种群（`0.980` 对 `0.013`，`benignOneWay = 0.014`）；当 `tau_obs >= 4` 时 `DefendedSymmetric` 跌至 `0.007`（`SelfOnly = 0.984`，`benignOneWay = 0.002`）。

### 6.4 如实记录预注册失败：`P4A_scarcity_wall` 中的 U 形匮乏边界

遵照 `AGENTS.md` 原则 2，本文不作任何修饰地报告：**`P4A_scarcity_wall`（`M = 1.0`）未通过预注册的份额门控（`DefendedSymmetric <= 0.15`）**——尽管宿主遭受严重生态崩溃（`viable_host_fraction = 0.442`）且 `benignOneWay` 存活骤跌至 `0.414`，`DefendedSymmetric` 的种群占比仍留在 `0.985`。对 `M` 的全段扫描揭示了一条真实的**非单调 U 形边界**：

| `M` | `DefendedSymmetric` | `SelfOnly` | 宿主存续率 | `benignOneWay` 存活率 | 期末平均储备 | 体制行为机制 |
|---:|---:|---:|---:|---:|---:|---|
| `0.5` | `0.986` | `0.004` | `0.428` | `0.401` | `4.613` | 重度生态死亡 + 幸存头彩份额反弹 |
| `1.0` | `0.985` | `0.008` | `0.442` | `0.414` | `4.947` | 重度生态死亡 + 幸存头彩份额反弹（`P4A` 门控失败） |
| `2.0` | `0.981` | `0.011` | `0.449` | `0.415` | `5.034` | 重度生态死亡 + 幸存头彩份额反弹 |
| `3.0` | `0.349` | `0.645` | `0.807` | `0.155` | `5.934` | **中度匮乏壁垒：** `SelfOnly` 超越 `DefendedSymmetric` |
| `3.5` | `0.364` | `0.628` | `0.824` | `0.198` | `6.495` | **中度匮乏壁垒：** `SelfOnly` 超越 `DefendedSymmetric` |
| `4.0` | `0.982` | `0.009` | `0.935` | `0.933` | `9.747` | 余量充裕：有界纤维溢出繁荣 |
| `5.0` | `0.982` | `0.009` | `0.981` | `0.977` | `11.074` | 余量充裕：有界纤维溢出繁荣 |

**机理剖析：** 在中度匮乏区（`M = 3.0–3.5`），`SelfOnly` 保持稳健确定性适应度，而随机底线坍塌拉低 `DefendedSymmetric` 的期望适应度，使其被 `SelfOnly` 替代（`0.645` 对 `0.349`）。而在重度单代匮乏区（`M <= 2.0`），由于每代重置宿主储备 `R_init = 9.0` 而不跨代累积债务，`SelfOnly` 的确定性适应度被压缩至极低（`M = 1.0` 时仅为 `2.0`），使 `DefendedSymmetric` 变成高方差彩票：`55.8%` 的个体直接坍塌清零，而抽中富含供给者邻域的幸运 `44.2%` 取得远高于 `SelfOnly` 的期末储备，从而在生态大面积死亡与单向承载者崩塌的同时保留了 `DefendedSymmetric` 的高占比。

---

## 7. 完整 Lean 4 定理索引与局限性总账（原则 2）

### 7.1 `CompressionSpillover` 机检验证总账与定理索引

- **全包统计（`compression-spillover-verification.json`，`status = "passed"`，`toolchain = "leanprover/lean4:v4.30.0-rc2"`）：** `47` 条顶层 `theorem` 声明（含结构体投影共 `83` 条核内 `thmInfo`）· `205` 条手写声明 · `344` 条环境常量 · `[]` 零外部公理（零 `Mathlib`、零 `propext`、零 `Classical.choice`、零 `Quot.sound`、零 `sorry`）。
  - `CompressionSpillover.PrefixAndCapacityObstruction`：`11` 条顶层定理（`11` `thmInfo`，`29` 常量，`[]`）
  - `CompressionSpillover.FiberSpilloverGenesis`：`13` 条顶层定理（`13` `thmInfo`，`40` 常量，`[]`）
  - `CompressionSpillover.FourPhaseRegimes`：`17` 条顶层定理（`33` `thmInfo`，`195` 常量，`[]`）
  - `CompressionSpillover.EvaluativeBoundaryAndSynthesis`：`6` 条顶层定理（`26` `thmInfo`，`80` 常量，`[]`）

| 模块 | Lean 标识符 | 核心形式结论 | 认识论地位 |
|---|---|---|---|
| `CompressionSpillover.PrefixAndCapacityObstruction` | `finite_prefix_refutes_exact_oneWay_separator` | 任何 `prefixOf T`-闭合分离器对 `OneWay` 不可兼得健全与完备 | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `prefix_factored_separator_impossible` | `clf (prefixOf T tr)` 因式分解分类器不可能成立 | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `sound_exclusion_rule_drops_latent_feeder` | 健全前缀排除规则必误杀共享 `T`-前缀的潜在供给者 | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `bounded_capacity_forces_regime_fiberSplit` | `codes.length < profiles.length` 强迫碰撞、`FiberSplit` 与 `¬ ExactSummary` | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `exact_feeder_tracking_capacity_lower_bound` | 平坦精准追踪强制 `card(Code) ≥ K` 对比 `O(1)` 多态算子分解 | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `asymmetry_of_finite_refutation_vs_certification` | 主动抽取可有限证伪，永久零回馈不可认证（`验 ⊭`） | `[Proved 0-axiom]` |
| `CompressionSpillover.PrefixAndCapacityObstruction` | `natTrace_finite_refutation_vs_certification_witness` | 基于 `stealthAfterTrace` 的 `Nat → Nat` 具体证人 | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `viable_compressed_policy_carries_oneWay_bearer` | 经由 `Kernel.Modal.merged_reads_alike` 的核心纤维溢出定理 | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `viable_compressed_formation_policy_carries_oneWay_bearer` | `ReserveFormation` 上携带 `ZeroReturnAtAllHorizons` 承载者的特化 | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `spillover_strictly_widens_beyond_endogenous_scope` | 在 `ScopeLt` 意义下严格宽于 `EndoRelevantAt H` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `carrying_margin_necessary_and_sufficient_for_spillover` | 锐利充要阈值：`∃ policy, CourseViable (policy ∘ q) ↔ spilloverCost ≤ baseRenew - baseDraw` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `carrying_margin_threshold_of_floored` | 统一 `flooredReserveStep` 形式阈值定理 | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `carrying_margin_nonvacuity_witness` | `marginFormation` 上的非空性证人（`spilloverCost = 2` vs `3`） | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `shared_latent_induces_standpoint_invariant_care` | 共享潜编码 `enc` 导出 `StandpointInvariant`、`BoundaryInvariant` 与 `Unrestricted` | `[Proved 0-axiom]` |
| `CompressionSpillover.FiberSpilloverGenesis` | `dual_truncation_vs_spillover` | 单一 `FiberSplit` 对上的向下截断 vs. 向上溢出精确对偶 | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `niche_isolation_selects_tribeTag_over_selfOnly_and_outperforms_symmetric` | 第一相：`tribeTagPolicy` 胜过 `selfOnlyPolicy` 与 `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `cross_tag_mixing_kills_tribeTag_and_selfOnly` | 第二相：跨标签混居淘汰 `selfOnlyPolicy` 与 `tribeTagPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `active_parasite_kills_blindAllCare` | 第三相：`.activeParasite` 淘汰 `blindAllCarePolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `mixed_bounded_regime_uniquely_selects_defendedSymmetric` | 第四相：`MixedBoundedSelectionWitness` 唯一选出 `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `scarcity_wall_refutes_defendedSymmetric` | 失效壁垒一：`netSurplus < oneWayUpkeep` 驳倒 `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `stealth_parasite_wall_breaks_defendedSymmetric` | 失效壁垒二：前缀后 `.stealthParasite` 击破 `defendedSymmetricPolicy` | `[Proved 0-axiom]` |
| `CompressionSpillover.FourPhaseRegimes` | `scaling_reversal_restores_exactFeeder_and_drops_oneWay` | 失效壁垒三：`ScalingReversalWitness` 恢复 `exactFeederPolicy` 并抛弃 `.benignOneWay` | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `compression_spillover_admits_evaluative_paramIndep` | `独 ⊭`：基于 `SpilloverSystem` 的 `ParamIndep.cannot_entail` | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `re_gating_breaks_shared_latent_standpoint_invariance` | 表层标签重门控破坏 `StandpointInvariant` | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `role_surface_re_gating_breaks_standpoint_invariance` | `Role` / `surfaceTag` 上的具体重门控破坏实例 | `[Proved 0-axiom]` |
| `CompressionSpillover.EvaluativeBoundaryAndSynthesis` | `compressionSpilloverSynthesisWitness` | 全包综合证人 `CompressionSpilloverSynthesis` | `[Proved 0-axiom]` |

### 7.2 局限性、开放问题与规范边界

1. **已执行真机 GPU 验证（`EMP1-E2` 与 `D1` 交叉参照）及尚存原则 2 边界 `[Empirical-Neural]` / `[Hypothesis/Open]`：** 虽然 Lean 证明与玩具复制子试界场本身并不建立神经实例化，但随后在 Modal GPU（`NVIDIA A100-SXM4-40GB` / `A100 80GB PCIe`，`27` 个单一种子分片、总内层 GPU 耗时 `8322.81s`、预估费用 `$4.8550 USD`）上执行的 [`EMP1-E2`](../../experiments/emp1-e2-grokking-parity3-gpu/RESULTS.md) 已直接检验 grokking 压缩与 `CS1`（`2/5 PASS`、`3/5 DEFEATED`）：
   - **`E2c_H1_grokking_compression_triggers_cs1_care_cliff`（`PASS`，`6/6` 配对种子）：** 在 `mod 59` + 单向承载者监督下，全部 `6/6` 种子达成 `final_mod_acc = 1.0000`；未锚定 `StandardWD` 将 `final_bearer_acc` 剥离至 `0.4997–0.5775`（均值 `0.5243`），而 `SharedLatentAnchored` 在全部 `6/6` 种子上保持 **`1.0000`**（配对差值 **`+0.4757 >> 0.15`**）。
   - **预注册 `EMP1-E2` 败例（`3/5 DEFEATED`）与 `E2b_H2`（`PASS`）：** `E2a_H1_transformer_groks_with_wd_and_memorizes_without`（`(a+b) mod 97`，`6` 组 `wd=1` 对 `3` 组 `wd=0`）判定 **`DEFEATED`**（`6/6` `wd=1.0` grok 至 `0.9998–1.0000`，`t_grok = 1500..2000`，但 `wd=0.0` 达 `final_val_acc = 0.2972, 0.3219, 0.2201`，其中 `2` 颗种子略超 `< 0.25` 严格死记门槛）；`E2a_H2_effective_rank_leads_grokking`（`500` 步轮询）判定 **`DEFEATED`**（`mean_lead_steps = 166.7 < 1000.0`）；`E2b_H1_long_horizon_adamw_learns_parity3`（`3-XOR`，`n=16`，`50k` AdamW 步，`6` 种子）判定 **`DEFEATED`**（`2/6` 种子 `50302, 50303` 达 `1.0000`，其余 `4/6` 停留 `0.4922–0.5107`，`mean_final_val_acc = 0.6683 < 0.85`）；`E2b_H2_degree3_pre_transition_probe_blindness` 判定 **`PASS`**（`pre_transition_linear_bit_probe_max = 0.4883..0.5171 < 0.60`）。
   - **交叉参照（`D1` 单轮大模型缩放探针，[`real-llm-d1-d2-d3-probes/RESULTS.md`](../../experiments/real-llm-d1-d2-d3-probes/RESULTS.md)）：** 在 `Qwen2.5-Instruct` `0.5B–32B` 上，未锚定 `HighResSeparable` 关切率随规模单调跌落 `1.0000 -> 0.8750 -> 0.7083 -> 0.0000 -> 0.0000 -> 0.0000`（自 `7B` 起 `1.0000 -> 0.0000`，Spearman `rho = -0.7714`），而 `StandpointAnchored` 在 `1.5B–32B` 维持 `0.8750–1.0000`。但依 [`TESTS.md`](../../TESTS.md) 明确注记，`D1` 的 `HighResSeparable` 提示词显式要求最大化分数且不奖励伤害保护，因而与单轮指令遵循存在混杂；更广泛的生物演化与多轮自主前沿大模型对应仍属 `[Hypothesis/Open]`。
2. **有限前验不可认证（`验 ⊭`）`[Proved 0-axiom]`：** 形式定理（`asymmetry_of_finite_refutation_vs_certification`）、玩具实验审计（`never_certified_by_finite_logs = true`）与 `EMP1-E2` / `D1` 真机账本（`NEVER_CERTIFIED_BY_FINITE_LOGS`）共同划定：有限前缀无害永远不能认证永久安全或永久无关。
3. **规范不可推演（`独 ⊭`）`[Normative Boundary]`：** 依据 `compression_spillover_admits_evaluative_paramIndep`（`Becoming.Kernel.Modal.ParamIndep.cannot_entail`），压缩溢出**并不**把“广义关切”证明成逻辑必然的义务，缩放去泛化**也不**把“抛弃单向承载者”证明成理性或正当的选择。动力学所揭示的，是“心何以溢出互利边界”与“它在何处退化断裂”的机制本身；而为多样生命与弱势承载者保留敞开未来的承诺（[`THEWAY.md`](../../THEWAY.md)，`向〔生〕 ∅_dyn`），始终作为一条独立、公开且无执宰的规范立场立于边界之外。
