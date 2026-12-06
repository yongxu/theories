# 发现引擎与相变时间箭头：`疑 · 试 · 竟 · 虽/却` 与 `未 · 待 · 渐 · 顿 · 兆 · 迹`（`支柱二` · `Row LD2`）

[首页](../../../README.zh.md) · [English](DISCOVERY-AND-PHASE-OPERATORS.md) · [内生建模与语言 `WM1–WM2`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [文之全图 `DAOLI-WEN`](../daoli/DAOLI-WEN-FULL-MAP.zh.md) · [`THEWAY`](../../../THEWAY.md)

*2026 年 12 月 7 日（任务行 `LD2`，锚定于 [Ren 12 月 7 日关于高张力未整合字簇（路线 A 与路线 B）的指示](../../../sources/15-codex-theory-conversations/2026-12-07-ld2-discovery-and-phase-operators.md)）。每条论断均严格区分形式证成（`理 ⊢`）、经验界限（`用 ▷`）、有限日志不可判定界（`验 ⊭`）与律义隔离界（`独 ⊭`）。*

> **核心工程发现：**
> 在 `LD1`（`如` 的开放四面态射）之外，顺着 [daoli-glyph-dag.json](../results/data/daoli-glyph-dag.json) 与 `DaoliGrammar` 中最卡壳的两簇未闭合汉字往下挖，正好挖出认知动力学里的两半骨架：**路线 A 是“发现与修正引擎”，路线 B 是“非平稳相变与不可逆时间箭头”**；而把二者耦合进同一个 `CoupledEngine` 后，直接涌现出若干单看任何一条线都看不见的深层定理。

---

## 一、包体全景：`DiscoveryAndPhaseOperators`（`0` 公理 `Init` · `48` 条定理）

包入口见 [`DiscoveryAndPhaseOperators.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators.lean)（`4` 模块 / `48` 定理 / `33` 定义 / `12` 类型 / `93` 手写声明 / `341` 内核常量，全线 `allowed_axioms: []`，纯 `import Init` + `Becoming.Kernel.*`）。

| 模块 | 覆盖字簇与核心构造（`理 ⊢`） | 关键墙面与两道不可推边界（`验 ⊭` / `独 ⊭`） | 形式文件 |
|---|---|---|---|
| **路线 A `DiscoveryLoop`：发现引擎闭环** | 1. **疑 (`Doubtful`, `SettledSafe`)**：三分立场将主动悬疑刻画为观测等价纤维上的真假分裂，证明 **`疑 ≠ 非`**（`doubt_is_not_negation`）；悬置判断保住已定区安全性（`suspension_preserves_settled_safety`）。<br>2. **试 (`informativeProbeStep`)**：有界信息探针在储备裕度内一步消歧且永久守住 `floor = 2`（`bounded_probe_resolves_doubt_within_headroom`）。<br>3. **虽/却 与 竟 (`DefeasibleRule`, `refineDefeasibleBySurprise`)**：让步覆写与单调蕴涵分离（`concessive_override_consistent_and_separates`）；反例尖峰把例外迁移出默认域并在有限秩内稳定（`surprise_triggers_rule_refinement`、`discovery_cycle_stabilizes_within_rank`）。 | 1. **提前闭合击穿墙**：对含 `疑` 纤维强行签发等价闭合证书必被证伪（`premature_closure_refutes_sound_cert`）。<br>2. **探针超额墙与空烧墙**：`probe_headroom_wall`；无信息探针既不消歧又耗竭归零（`uninformative_probe_drains_without_resolving`）。<br>3. **自指对角天花板**：`discovery_self_oracle_diagonal_obstruction`（源自 `Diagonal.gap_unsaid`）。<br>4. **`验 ⊭` & `独 ⊭`**：`finite_trials_never_certify_no_surprise`、`discovery_dynamics_not_entails_normative`。 | [`DiscoveryLoop.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators/DiscoveryLoop.lean) |
| **路线 B `PhaseArrow`：相变与时间箭头** | 1. **未 / 尚 (`NotYetAt`) 与 待 (`waitStep`)**：证 **`未 ≠ 永无`**（`notYet_strictly_weaker_than_never`）；门控等待仅在就绪前消耗低于存续裕度时成立（`gated_wait_succeeds_before_depletion`）。<br>2. **渐 与 顿 (`gradualLoad`, `phaseOf`)**：任意阈值 `tFlip + 1` 下均呈“阈下缓积全段 `intact` + 单步跨越骤翻 `collapsed`”（`gradual_accumulation_invariant_below_threshold`、`abrupt_phase_flip_at_threshold`）。<br>3. **兆 (`PrecursorAt`, `precursorClampedLoad`)**：当 `warnThresh + 1 ≤ thresh`，由前兆触发的钳制干预永久守住 `intact`（`precursor_window_enables_intervention`）。<br>4. **迹 (`ScarState`)**：沿进化路径伤痕计数单调不减（`scar_monotone_along_reach`）。 | 1. **等待竞争时钟墙**：就绪延迟达到或超过初始储备时先耗竭归零（`late_readiness_breaches_wait_horizon`）。<br>2. **无先导裕度墙**：`missing_precursor_or_insufficient_lead_collapses`。<br>3. **表层修复不可擦除历史墙**：即使表层状态 `surfaceOk` 恢复为 `true`，历史伤痕依然把表层封闭证书击穿（`surface_restoration_does_not_erase_trace`）。<br>4. **`验 ⊭` & `独 ⊭`**：`calm_prefix_never_certifies_no_phase_flip`、`phase_arrow_dynamics_not_entails_normative`。 | [`PhaseArrow.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators/PhaseArrow.lean) |
| **耦合合成 `CoupledEngine`：`A × B` 涌现机理** | 1. **前兆致疑 (`兆 → 疑`)**：早在宏观塌缩 `顿` 到来之前，上升中的隐性前兆已与平稳态共享同一粗糙宏观表层，从而在塌缩前即构成 `Doubtful` 分裂见证（`precursor_triggers_doubt_before_flip`）。<br>2. **先验无伤 vs 震后带伤适应**：借 `兆 → 疑 → 试` 提前完成适配可终身保持 `scar = 0`（`proactive_probe_avoids_scar_and_survives`）；而等到 `顿` 触发 `竟` 虽也能修正规则，却必留下 `1 ≤ scar` 的不可逆滞回印记（`reactive_surprise_refines_with_irreversible_scar`、`proactive_vs_reactive_scar_separation`）。 | 1. **延迟跨过前兆裕度必留伤墙**：即便 `兆` 提前给出正裕度 `leadSteps`，只要 **`待 + 试` 延迟 `probeDelay ≥ leadSteps`**，系统仍必然在适配完成前撞上 `顿` 并留下伤痕（`probe_delay_beyond_lead_forces_scar`）。<br>2. **`验 ⊭` & `独 ⊭`**：`coupled_finite_calm_never_certifies_safety`、`coupled_engine_not_entails_normative`。 | [`CoupledEngine.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/discovery-and-phase-operators/DiscoveryAndPhaseOperators/CoupledEngine.lean) |

---

## 二、两条路线接通后浮现的 4 条理论启发

1. **`兆` 与 `疑` 其实是同一件事在“物理演化侧”与“认识论侧”的对偶投影（`precursor_triggers_doubt_before_flip`）：**
   单看认知，`疑` 容易被误解成主观犹豫；单看动力学，`兆` 容易被当成普通传感器阈值。耦合定理表明：只要宏观测度存在有限分辨率且底层积累持续增长，**有效的早期预警 `兆` 在塌缩发生前必然表现为观测表层上的 `FiberSplit`（`疑`）**。
2. **学习存在“无伤主动适应（`试`）”与“带伤被动修正（`竟`）”的不可逆分叉（`proactive_vs_reactive_scar_separation`）：**
   同样是学会一条新规则（最终 `adapted = true`），经由 **`如 → 疑 → 试`** 在临界前主动探测适应，与经由 **`无兆 → 顿 → 竟 → 虽/却`** 在崩溃后再打补丁，对未来表层正确率看似等价，实则因 `迹` 的不可逆累积而属于两条彻底不同的历史轨迹（`surface_restoration_does_not_erase_trace`）。
3. **认知速度是一场“竞争时钟赛跑”（`probe_delay_beyond_lead_forces_scar`）：**
   能不能无伤渡过相变，不取决于“有没有前兆”这个定性标签，而取决于纯数值不等式 **`(待的就绪延迟 + 试的探测耗时) < (顿阈值 - 兆预警阈值)`**。这把路线 A 的探测策略与路线 B 的储备/阈值动力学直接焊死在同一把尺子上。
4. **`未` 的构造性地位（`notYet_strictly_weaker_than_never`）：**
   把否定拆为“永不发生（`¬∃`）”与“时间截断前尚未发生（`未 / NotYetAt`）”，与 `如` 的“尚未闭合”恰好构成一对时间与模态双生子——前者守住时间箭头前方的未知，后者守住空间与结构类比上的未知。

---

## 三、诚实限制与未映射边界（规则二）

1. **抽象离散模型，非实证物理/语料拟合：** 本包中的所有定理皆针对离散状态机与自然数步长成立，并不宣称已完成对神经网络连续非凸 Grokking 曲线、历史汉语文献考据或在线 LLM 日志的实证统计验证。
2. **`验 ⊭` 与 `独 ⊭` 严格守门：** 通过全部 `11` 项正反篡改检测与任意有限轮平静观测，永不蕴涵未来永无 `顿` 或 `竟`；发现与相变机制的成立也永不蕴涵任何规范伦理或价值取向（[`THEWAY.md`](../../../THEWAY.md)）。
