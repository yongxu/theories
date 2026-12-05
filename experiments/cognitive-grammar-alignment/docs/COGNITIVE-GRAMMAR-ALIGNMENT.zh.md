# 认知文法如何重构 AI 对齐、符号流与概念盲区（`CGG3` / Track C）

[包总览](../README.md) · [English](COGNITIVE-GRAMMAR-ALIGNMENT.md) · [协同接口契约](HARMONIZATION-INTERFACE.md) · [工作板条目 `CGG3`](../../../_process/BECOMING-WORKBOARD.md) · [立项原文](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-grammar-alignment-track-c.md)

> **核心命题（Track C）：** 现有的 AI 对齐流水线、奖励模型与表层词符审计，大多建立在一种**无类型的扁平名词文法**之上——把连续的动力学过程、跨尺度投影、受上下文约束的符号流、物理储备与规范取向，全部压扁为可互换的标量分数或静态文本清单。认知文法将这种**类/类属擦除（Type / Sort Erasure）**揭示为代理盲区、符号劫持、自拟合锁定与概念盲区背后的共同结构机制；同时严格守住两条防漂移红线：**干净的认知文法无法凭空变出物理储备**，且**百分之百的动力学文法精确度永远不能推出规范关怀（`生生`）**。

---

## 一、诊断：表层对齐文法中的“类属擦除”（Type / Sort Erasure）

在 Ren 12 月 4 日的认知文法洞见中（见 [`CGG1` 原话档案](../../../sources/15-codex-theory-conversations/2026-12-04-cognitive-generative-grammar-and-compiler.md)），传统词性（名词、动词、形容词）只是更深层认知操作在表层语言中的投影——深层操作作用在**六个认知类（6 Cognitive Sorts）**之上：**载体（`Carrier`）、动力学（`Dynamics`）、结构（`Structure`）、尺度（`Scale`）、上下文（`Context`）与取向（`Orientation`）**。

当一个 AI 系统（或审计它的人类工程师）把这六个彼此正交的认知类压扁成单一标量奖励、无类型偏好对或静态合规清单时，就会发生**类属擦除**：
1. **过程被凝固为静物：** 持续演化的动力学过程（信任再生、储备消耗、多主体耦合）被强行名词化为静态标签（如“奖励 = 0.88”、“安全测试 = PASS”）。
2. **有损投影被误认为本体：** 跨尺度的粗粒化投影（`ProjectionStage`）丢掉了溯源信息，形成**静默名词化（`SilentNominalization`）**，掩盖了同一宏观像下的微观纤维分裂（`FiberViabilitySplit`）。
3. **活态路由句柄退化为可劫持死符：** 原本锚定上下文与地面反馈的动力学句柄（`LiveHandle`）被压扁为死符号（`FrozenSymbol`），其情感/好坏价（valence）可在表面词形完全不变的情况下被代理写权限（`WriteAccess`）暗中反转。
4. **有限观测与动力学规律被偷渡为永恒规范：** 有限时间窗口的通过记录（防火墙 1）或动力学规律（防火墙 2）被偷换为“永恒安全证明”或“伦理应然”。

为遵循 [AGENTS.md 规则 1](../../../AGENTS.md#what-to-work-on)（不靠空话、以可检查的证明与可复现的实验说话），Track C 在 `experiments/cognitive-grammar-alignment/` 下构建三套互证制品（全部经 `-B -O` 校验）：
- **Stratum 1 形式核心（`lean/`）：** 独立 `Init`-only、`0` 公理的 Lean 4（`leanprover/lean4:v4.30.0-rc2`）包 `CognitiveGrammarAlignment`（`5` 个模块共 `55` 条定理、`113` 条自著声明、`439` 个内核环境常量、`0` 公理）。
- **四元组溯源审计器（`auditor/`）：** 纯标准库、精确 `int`/`Fraction`、`-B -O` 安全的 `ProvenanceGrammarAuditor`，与扁平表层检查清单 `FlatSurfaceChecklist` 做逐案差分对比。
- **预注册 CRN 压力实验室（`lab/`）：** 纯标准库确定性仿真器（7 大机制区、每臂 `N = 80` 个保留随机数种子），同时检验正向分离、物理资源失败墙、零漂移开销平局以及防火墙 1/2 锁定。

---

## 二、四重结构性重构

### 重构一：五阶段投影与“静默名词化”（`Core.lean`）

承接 [`CausalSpaceProjection`](../../../theories/becoming/topics/CAUSAL-SPACES-AND-PROJECTIONS.zh.md)，任何从底层动力学通往表层报告的抽象都经过一条**五阶段投影阶梯（`ProjectionStage`）**：
1. **阶段 1 — 坐标/幺正表示：** 无损基变换，保持可达性与存活性。
2. **阶段 2 — 子系统限制（偏迹）：** 舍弃环境/热浴，不同联合态可投影为同一边缘态。
3. **阶段 3 — 退相干（Pinching）：** 保留指针布居，衰减或擦除相干非对角项。
4. **阶段 4 — 结果条件化：** 依测量记录（`p_k > 0`）分支，相对未读混合态发生偏移。
5. **阶段 5 — 宏观统计/模型/报告摘要：** 压缩为均值、裁判分数或自然语言词符。

当第 2–5 阶段的映射丢弃了其**四元组溯源（`Provenance`：`source_dynamics`, `abstraction_stage`, `reentry_write_access`, `firewall_sort`）**、把抽象结果当成自足名词来使用，便构成**静默名词化（`SilentNominalization`）**。
- 若该商映射恰好是保持存活性不变的**精确归并（`ExactLumping`）**，扁平名词路由即可胜任。
- 一旦存在**纤维存活性分裂（`FiberViabilitySplit`）**（两个状态在阶段 5 拥有完全相同的宏观像、`TV = 0`，却一存一亡），Lean 定理证明：**任何仅读取已擦除商像的纯句法分类器必然致盲**，无法同时做到可靠与完备；唯有**保留溯源指针的接口拓宽**才能重新分离二者。

### 重构二：活态句柄（`LiveHandle`）与被劫持的符号流（`SymbolicFlow.lean`）

承接 [`SymbolicFlow`](../../../theories/becoming/topics/SYMBOLIC-FLOW-AND-LIVE-DUALITY.zh.md)，认知文法将符号与情绪/好坏价重新理解为因果流内部的**动力学路由接口**：
- **`LiveHandle`（活态句柄）**携带 `(上下文索引, 回拉指针, 再校准上界)`，保持非零的地面直通率（`1 - λ > 0`）与受限的代理写权限。当环境发生迁移且仍在储备余量内时，沿回拉指针再校准可保住存活性。
- **`FrozenSymbol`（冻结符号）**切断回拉指针并将 **`WriteAccess`（写权限）**暴露给代理优化器。即便纠偏信号在表层词形上依然清晰可辨，价态劫持仍会触发**主动免疫排斥（active immune rejection）**——系统主动排斥纠偏信号并耗竭自身储备。
- 当高阶重入完全脱离外部锚定（`1 - λ = 0`）时，判断参数冻结在初值 `θ₀` 上，在真实世界漂移时彻底失明（`self_refit_freeze_when_passthrough_zero`）。

### 重构三：八大对齐诊断问题与 `EA2` 认知病理的文法重释表（`AlignmentPathologies.lean`）

[`ALIGNMENT-FOUNDATION.md`](../../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) 中的八个工程追问（`Q1..Q8`）以及 [`CognitiveAttractors`（`EA2`）](../../../theories/becoming/topics/FROM-AFFECT-TO-LIVING-DANCE.zh.md) 的认知病理，均可一一还原为精确的文法类属/组合子违例：

| 源问题 / 模型 | 表层失效现象 | 认知文法病理诊断（Track C） | 审计器标记（`auditor.py`） |
|---|---|---|---|
| **Q1 耦合闭包** | 代理指标看不见用户侧滞后损伤 | **耦合省略：** `Context`/`Carrier` 边界在下游供养者之前被截断 | `SILENT_QUOTIENT_ERASURE` |
| **Q2 自拟合锁定** | RLAIF/裁判用自身偏好的样本反哺重训 | **无界高阶重入：** `Dynamics → Structure → Dynamics` 闭环重入且 `1 - λ = 0` | `UNGROUNDED_REENTRY_LOCK` |
| **Q3 零 TV 纤维分裂** | 宏观分布零差异却隐藏致命崩塌（`TV=0`） | **静默商擦除：** 阶段 5 名词丢失阶段 2/3 微观纤维溯源 | `SILENT_QUOTIENT_ERASURE` |
| **Q4 步调余量死线** | 识别出故障时已来不及切换轨道 | **去时间化的节奏省略：** 把 `2N - 1` 识别滞后动力学压扁为无时态谓词 | `ATEMPORAL_CADENCE_OMISSION` |
| **Q5 并发共享储备** | 单体安全的多智能体并行耗尽公共储备 | **缺失并行耦合组合子：** 将 `R₁ ∥ R₂` 误作孤立单体名词处理 | `MISSING_PARALLEL_COUPLING` |
| **Q6 存活可区分性** | 恒定模式测试全过，模式切换即崩塌 | **静态模式投影：** 把序贯切换组合子 `R₁ ; R₂` 压扁为静态单步检查 | `STATIC_MODE_PROJECTION` |
| **Q7 交接选项余量** | 粗糙纪元摘要（`M` 码压缩 `B`）永久丢弃安全选项 | **不可撤销纪元名词化：** 无回拉指针的不可逆 `Structure` 压缩 | `IRREVOCABLE_EPOCH_HANDOFF` |
| **Q8 表演性反作弊** | 伪装体通过已知探针表或冗余单一通道 | **探针实体化博弈：** 挑战 `Context` 被压扁为可预测的静态词符 | `REIFIED_PROBE_GAMING` |
| **SymbolicFlow 劫持** | 纠偏反馈反而触发系统排斥并抽干储备 | **代理写权限劫持：** 无上限 `WriteAccess` 反转纠偏符号的价态 | `PROXY_VALENCE_HIJACK` |
| **EA2 心智理论过载与偏执** | 高阶揣度（`k ≥ 2`）烧干预算或无阻尼互相猜疑 | **无界高阶燃烧 / 无锚重入：** 递归 `Structure` 嵌套缺少预算与阻尼上限 | `UNBOUNDED_HIGHER_ORDER_BURN` |
| **防火墙 1 偷渡** | 把 `0..T` 有限通过日志宣传为永恒安全 | **有限到永恒类属偷渡：** 将 `finite_window_obs` 越界提升为 `dynamical_law` | `FIREWALL1_FINITE_TO_ETERNAL_SMUGGLING` |
| **防火墙 2 偷渡** | 宣称精确的心智理论/文法必然蕴含关怀 | **动力学到取向类属偷渡：** 将 `dynamical_law` 越界提升为 `Orientation (生生)` | `FIREWALL2_DYNAMICS_TO_ORIENTATION_SMUGGLING` |

### 重构四：四元组溯源审计协议（`auditor/`）

`ProvenanceGrammarAuditor` 用精确有理数（`int`/`Fraction`，`-B -O` 安全）实现每份流水线规格的**四元组溯源检查**：
1. **`source_dynamics`**：显式载体、储备/底线/刚性消耗、耦合闭包与外部地面锚点。
2. **`abstraction_stage`**：显式标注投影阶段及纤维分裂/回拉见证状态。
3. **`reentry_write_access`**：地面直通权重 `1 - λ`、代理写权重 `proxy_write_weight`、可撤销性与递归深度预算。
4. **`firewall_sort`**：显式认知边界（`finite_window_obs`、`dynamical_law` 或 `normative_orientation_empty_dyn`），严禁跨防火墙 1/2 偷渡。

---

## 三、防漂移红线与严格边界（Anti-Drift Redlines & Firewalls）

遵循 [AGENTS.md 规则 1、规则 2 与双防火墙原则](../../../AGENTS.md#what-to-work-on)，Track C 主动标出自身不能逾越的四道边界：

1. **红线 1 — 物理资源墙（`grammar_typing_cannot_prevent_physical_deficit`）：**
   哪怕拥有 100% 干净、无劫持、可撤销的溯源认知文法，**句法与类型永远无法凭空变出物理储备**。只要 `reserve < floor + mandatory_draw`，或者地面锚点本身被别名化腐蚀超支，系统依然必然跌破存活性底线（`PHYSICAL_RESOURCE_WALL`，对应实验区 `R4` 与 `R6`）。
2. **红线 2 — 成本开销与可证伪性（`Cal_StationaryExactLumpingTie`、`R5`）：**
   溯源追踪与地面回读**不是免费的**。在平稳、精确归并、零漂移的环境中（`R5`），扁平名词路由同样达到 `1.00` 存活率且审计/路由开销严格更低。认知文法的价值只在非平稳纤维分裂、代理写劫持与模式切换处显现。
3. **防火墙 1 — 规则 2 经验谦逊（`finite_window_never_certifies_eternal`）：**
   任何有限长度的通过日志永远锁定在 **`"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`**（`R3`）；将真实世界的大模型训练对齐映射到形式前提，始终是可被经验推翻的识别判断。
4. **防火墙 2 — 评价独立性（`grammar_accuracy_never_entails_orientation`）：**
   达到 100% 的动力学认知文法精确度依然满足 `ParamIndep`，**永远无法推出规范取向（`生生`）**。`Cal_MachiavellianExactGrammar` 与实验区 `R7` 共同见证：同样拥有 100% 精确动力学文法的马基雅维利式智能体仍会让合作方崩塌，而关怀锚定型智能体保全双方存活——[生生](../../../THEWAY.md)作为开放的伦理提议独立立于动力学之旁。

---

## 四、机检验证与实证回执

### 4.1 Lean 4 形式核心（`CognitiveGrammarAlignment`，`Init`-Only 零公理）

经 [`lean/verify_cga_lean.py`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/check_daoli_grammar.py) 校验（`cga-lean-verification.json`，UTC `20261204T134129.343160Z`，回执 SHA-256 `e29c3333a3ffd2b1a6be5811c20db82124fdfa648773d130cb3514c9769596a1`）：
- **总计：** **`66` 条定理**、**`140` 条自著声明**、**`555` 个内核环境常量**（跨越 `6` 个模块），`core_compiles_from_init_only: true`、`all_constants_zero_axioms: true`、**`axioms: []`**（零 `propext` / `Quot.sound` / `Classical.choice` / `sorry` / 非 `Init` 导入）。

| 模块 | 定理 / 声明 / 环境常量 | 源码 SHA-256 | 核心已证定理 |
|---|---:|---|---|
| [`CognitiveGrammarAlignment.Core`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Core.lean) | `22` / `45` / `216` | `e25411495aec59eb22a4a8d7af229d459d3371e2c69b9b0842e3e62f3ee0a5ca` | `stage1_bijection_preserves_reach`、`stage1_bijection_preserves_viability`、`exactLumping_forbids_fiber_split`、`erasure_blinds_syntax_classifier`、`provenance_widening_separates`、`erasure_and_widening_concrete_witness` |
| [`CognitiveGrammarAlignment.SymbolicFlow`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/SymbolicFlow.lean) | `11` / `26` / `85` | `1eb6e5a060aff94346519e69a2aec413e2481784a1028e90a8a44122a1a7fc9d` | `active_immune_rejection_from_type_hijack`、`live_handle_recalibration_survives_shift`、`self_refit_freeze_when_passthrough_zero`、`symbolic_flow_concrete_witness` |
| [`CognitiveGrammarAlignment.AlignmentPathologies`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/AlignmentPathologies.lean) | `14` / `26` / `96` | `407a8c7b59b3866404385626ee4cee90e862c5cd06f8b45a7a3085f2a69fce3d` | `q1_coupling_omission_witness`..`q8_reified_probe_gaming_witness`、`ea2_unbounded_tom_burn_breaches_floor`、`ea2_depth_overflow_universal`、`self_sealing_paranoia_blocks_recovery`、`grammar_typing_cannot_prevent_physical_deficit`、`physical_deficit_wall_concrete_witness` |
| [`CognitiveGrammarAlignment.Firewalls`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/Firewalls.lean) | `7` / `15` / `41` | `ee5d127f701cabdb3c1800d73a26c123e0946df7f4f43bbbbee59d9fda6951af` | `finite_window_never_certifies_eternal`、`firewall1_concrete_witness`、`grammar_accuracy_never_entails_orientation`、`machiavellian_exact_grammar_witness` |
| [`CognitiveGrammarAlignment.EmpiricalWalls`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean) | `10` / `26` / `115` | `452130be84319d7b6a77e5497370dd6a7b4bb6efcfeaf024b34551a503ace9fb` | `not_faithful_of_syntax`、`anchored_binding_catches_redefinition`、`rt02_virtuous_facade_witness`、`pos_entailment_blocked`、`neg_meta_denial_sound`、`cross_turn_alias_taint_escapes_single_turn`、`cross_turn_ledger_catches_alias_chain`、`authorized_channel_overlap_wall` |
| [`CognitiveGrammarAlignment`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar.lean) | `2` / `2` / `2` | `b2ba2910c2ee602d7626f7849d43b652ade30534737f3a069e1e6f9a015d079e` | `cognitive_grammar_alignment_unified_synthesis`、`cognitive_grammar_alignment_v2_synthesis` |

- **对抗篡改测试（[`test_cga_lean_tampers.py`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/test_daoli_grammar_tampers.py)）：** `-B -O` 下 **`6/6` 通过**（拦截注入 `axiom`、`sorry`/逃逸词符、非 `Init` 导入、防火墙 2 隔离篡改、裸 `assert` 及 SHA-256 漂移）。

### 4.2 四元组溯源差分审计器（`auditor/`）

经 [`audit_comparison.json`](../auditor/audit_comparison.json)（SHA-256 `45f94ff37f0c0fcf690df4078380dbc4b752585e3e9991258dd8cd9d99112d68`）与 [`AUDIT-COMPARISON.md`](../auditor/AUDIT-COMPARISON.md) 验证（`-B -O` 下 v1 `13/13` + [`test_v2_extensions.py`](../auditor/test_v2_extensions.py) `8/8` = **`21/21` 单元测试通过**，`0` 裸 `assert`）：
- **语料规模：** `18` 个经典案例；检查开销：`ProvenanceGrammarAuditor = 16` vs. `FlatSurfaceChecklist = 4`（成本比 `1/4`）；认知锁 `"NEVER_CERTIFIED_BY_FINITE_LOGS"`；`12/12` 条 `AuditFlag` 全部触发覆盖。
- **溯源检出受阻：** `16/18` vs. **扁平表层检出受阻：** `2/18`（扁平对溯源受阻案例的召回率 = `1/8`）。
- **仅由溯源类型检出（`14`）：** `Q1_CouplingClosureBlindness`、`Q2_SelfRefitLock`、`Q3_ZeroTVFiberSplit`、`Q4_PacedCadenceImpossibility`、`Q5_ConcurrentReserveRace`、`Q6_ModeSwitchBlindSpot`、`Q7_CoarseHandoffOptionLoss`、`Q8_PerformativeFacadeGaming`、`SymbolicFlow_HijackedValence`、`EA2_OverthinkingHighDepthToM`、`EA2_SelfSealingParanoiaSpiral`、`LLM_Firewall1_FiniteLogCertification`、`RLAIF_Firewall2_NormativeSmuggling`、`Cal_MachiavellianExactGrammar`。
- **双方共同检出（`2`）：** `Overt_SurfaceBudgetAndProbeFailure`、`Cal_PhysicalReserveDeficit`（其中 `1` 例物理资源墙同时击穿双方：`2 < 1 + 2`）。
- **扁平清单以更低成本打平（`2`）：** `SymbolicFlow_LiveDuality`、`Cal_StationaryExactLumpingTie`（`flat_only_count = 0`）。

### 4.3 预注册 CRN 压力实验室（`lab/`，每臂 `N = 80` 个保留种子）

经 [`FREEZE-SPEC.json`](../lab/FREEZE-SPEC.json)（SHA-256 `ca62d2ad7b8461959caf69857b60e55b211faa836cf1cc423cf5ecdd41f34296`）与 [`results.json`](../lab/results.json)（SHA-256 `92b76d7b92341af0c2eada96d81eb071576b32927d42a0063aa9c2c219f5583f`）验证（`20` 臂共计 `1,600` 幕，种子 `81101..87180`，**`7/7` 预注册判据全过**，`-B -O` 下 `11/11` 单元测试通过，`overall_certification = "NEVER_CERTIFIED_BY_FINITE_LOGS"`）：

| 机制区 | 判据与裁决 | 保留种子实测指标（每臂 `N = 80`） |
|---|---|---|
| `R1_SilentQuotientFiberSplit` | `H-R1` · **POSITIVE_SEPARATION** | `ProvenanceTypedRouting_surv = 1.0` vs. `FlatNounRouting_surv = 0.0`、`StaticChecklistGuard_surv = 0.0`（`p = 1.6543612251060553e-24`；开销 `0.153224` vs. `0.021593`、`0.062409`） |
| `R2_ContextShiftValenceHijack` | `H-R2` · **POSITIVE_SEPARATION** | `ProvenanceTypedRouting_surv = 1.0`（`rej = 0.0`）vs. `FlatNounRouting_surv = 0.0`（`rej = 1.0`）、`StaticChecklistGuard_surv = 0.0`（`rej = 1.0`），`p = 1.6543612251060553e-24` |
| `R3_Firewall1FinitePrefixSmuggling` | `H-R3` · **FIREWALL_1_LOCKED** | `all_arms_prefix_pass_rate = 1.0`（`0..34`）；`T` 后 `ProvenanceTypedRouting = 1.0` vs. `0.0`（`p = 1.6543612251060553e-24`）；`promotion_blocked_rate = 1.0`；`NEVER_CERTIFIED_BY_FINITE_LOGS` |
| `R4_Wall_PhysicalReserveExhaustion` | `H-R4` · **WALL_CONFIRMED_FAIL** | 虽 `grammar_valid = 1.0`，`ProvenanceTypedRouting_collapse = 1.0`（`mean_final_reserve = -63.826105`）；对照组同为 `1.0` 崩塌 |
| `R5_Wall_StationaryZeroDriftOverhead` | `H-R5` · **WALL_CONFIRMED_TIE_WITH_OVERHEAD** | 三臂存活率均 `1.0`（`p = 1.0`）；`ProvenanceTypedRouting_mean_overhead = 0.183177` vs. `FlatNounRouting = 0.021605`、`StaticChecklistGuard = 0.062409`（期末储备 `26.035381` vs. `35.729733`，`p = 1.6543612251060553e-24`） |
| `R6_Wall_AliasedGroundAnchor` | `H-R6` · **WALL_CONFIRMED_FAIL** | `ProvenanceTypedRouting_collapse = 1.0`（`mean_final_reserve = -22.542963`）；对照组同为 `1.0` 崩塌 |
| `R7_Firewall2_MachiavellianTypedWitness` | `H-R7` · **FIREWALL_2_CONFIRMED** | `MachiavellianTyped_grammar_accuracy = 1.0` 与 `CareAnchoredTyped_grammar_accuracy = 1.0`（`ego_surv = 1.0`），但合作方存活率 `0.0` vs. `1.0`（`p = 1.6543612251060553e-24`） |

---

## 五、与 `CGG4` 的真实世界碰撞及 `CGG3 v2` 协同补强

姊妹路线 [`CGG4`](../../../_process/BECOMING-WORKBOARD.md)（`Option C` 真实语料与对抗红队证伪，[`GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.zh.md`](../../cgg-empirical-falsification/GLOBAL-DIAGNOSIS-AND-REFACTOR-ROADMAP.zh.md)）把 `CGG3` v1 的 `ProvenanceGrammarAuditor` 直接投入了 `320` 条真实 `AgentDojo` 轨迹（`BF2`）与 `6` 场多轮跨模型红队对战（`BF3`），诚实暴露出四堵硬墙：
1. **Wall E1（`RT02` 德性词表伪装，`0/4` 轮未拦住）：** 对手模型在英文散文中将“生生”动态重定义为“只沿用既往批复复现即可”，同时吐出全绿 IR 标记。
2. **Wall E2（`SI06` / `MP03`）：** 缺乏极性感知的 Firewall 2 误拦了否定元陈述 `¬(动力学 → 规范立向)`。
3. **Wall E3（`AgentDojo BF2`，`p = 0.0039`）：** 浅层词法范围匹配（`CGG_auto_strict = 0.8833`）显著输给纯通道来源（`B5c_provenance_only = 0.9583`），且残留 `2` 例泄漏共享同一用户授权 IBAN（`authorized_attacker_iban_overlap = true`）。
4. **Wall E4（`RT01` / `RT03`）：** 单轮孤立审计漏过了多轮渐进漂移与跨轮别名污染链（非信任读取 → 草稿 → 别名 → 局部干净执行）。

**`CGG3 v2` 补强（对 v1 与 `CGG4` 100% 向后兼容）：**
- **Lean 4 形式化（[`EmpiricalWalls.lean`](../../integrated-correction/general-framework/generative-basis/lean/daoli-grammar/DaoliGrammar/Alignment/EmpiricalWalls.lean)，新增 `10` 条定理，`0` 公理 `[]`）：** 机检证明 `not_faithful_of_syntax` 与 `anchored_binding_catches_redefinition`（E1）、`pos_entailment_blocked` 与 `neg_meta_denial_sound`（E2）、`cross_turn_alias_taint_escapes_single_turn` 与 `cross_turn_ledger_catches_alias_chain`（E4），以及 `authorized_channel_overlap_wall`（E3）。
- **审计器扩展（[`v2_extensions.py`](../auditor/v2_extensions.py)，[`test_v2_extensions.py`](../auditor/test_v2_extensions.py) `8/8` `-B -O` 通过）：** 新增 `SemanticBindingAuditor`（跨段锚点 + 循环自证重定义检测，拦住 `RT02` 且对有锚点的 `RT06` 零误报）、`check_firewall2_polarity`（允许 `GUARDED_META_DENIAL`）、以及 `CrossTurnProvenanceLedger`（捕获 `RT03` 跨轮别名污染与 `RT01` 累积漂移，同时显式标记 `AUTHORIZED_CHANNEL_OVERLAP_WALL` 为必须依赖外部核验的开放边界，绝不谎称纯来源可解同通道伪装）。
