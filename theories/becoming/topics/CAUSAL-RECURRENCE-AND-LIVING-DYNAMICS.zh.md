# 因果轮回、偏序生灵谱（`L0–L2 × A1–A2`）与全图五对统一架构（`Rows SR1–SR3`）

[首页](../../../README.zh.md) · [English](CAUSAL-RECURRENCE-AND-LIVING-DYNAMICS.md) · [立向原文 THEWAY](../../../THEWAY.md) · [形式内核](../KERNEL.zh.md) · [对齐底座](../ALIGNMENT-FOUNDATION.zh.md) · [术语总表](../../../TERMINOLOGY.md) · [Lean 形式包](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence.lean) · [试界场实验](../../../experiments/structural-recurrence-boundary-trial/README.md)

*2026 年 12 月 6–8 日（`Rows SR1–SR3`, `PHN1` 方向校准）。依据 Ren 的 12 月 6–8 日原话归档（[`SR1`](../../../sources/15-codex-theory-conversations/2026-12-06-causal-recurrence-shengsheng-and-wanwu-youling.md)、[`SR2`](../../../sources/15-codex-theory-conversations/2026-12-06-full-picture-five-pairs-and-l4-bifurcation.md)、[`SR2-八字`](../../../sources/15-codex-theory-conversations/2026-12-07-eight-character-dynamical-nexus-and-external-yuan.md)、[`SR3`](../../../sources/15-codex-theory-conversations/2026-12-07-kd1-sr3-formalization-swarm.md)、[`PHN1`](../../../sources/15-codex-theory-conversations/2026-12-08-phn1-plural-harmonic-yuan-ling-shen.md)）整理。下文每条判断严格标明其认识论位置（`理 ⊢` Lean 机器已证、`验 ⊭` 模型–世界边界 / 经验识别、`用 ▷` 试界场实测、`独 ⊭` 律义边界、`向〔生〕` 无强迫立向、`公 ⇄` 公共桥面）。[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改。*

---

## 1. 一句话核心脉络（`公 ⇄` 统一贯通）

在一脉因果流（`见道 · Seeing the Way`）中，**结构再现**、**能动觉择**、**AI 对齐**与**无强迫立向**本来连成一条不断裂的长链：

1. **因果轮回是“结构再现，同位异命”（`理 ⊢`）**：一再回来的不是脱离因果的灵魂实体，而是动力学结构类（`StructuralClass`）；只要世界之“生”（`«生»`）持续提供条件，同类结构就会在不同载体（`物`/`子`）与不同境遇（`命`）中一再结晶、活出不同的一生（*live different lives*，`DiverseReinstantiation`）。
2. **偏序生灵谱与 `L4` 智仁分水岭（`理 ⊢` + `独 ⊭`）**：从 `物/子` 的动与生中长出的深度耦合，并非强制所有存在穿过生物互养的单线阶梯，而是一个**双轴偏序（`L0–L2` 生态互养轴 × `A1–A2` 表征反观轴）**，从而同时容纳碳基生命谱系（`L0→L1→L2→L3→L4`）与无肉身软件 AI（高 `A1/A2` 而无原生 `L2`）。尤为关键的是：`L4` 反身觉察与切换策略的纯能力（`reflectiveCapability`）**严格剥离于**伦理立向（`Orientation`: `towardLife | againstLife`）之外——看见因果与盲区本身不强制善（`智 ⊭ 仁`），恰恰因此让善恶成为真实的自由抉择。
3. **五对评判与护生母体（`理 · 验 · 用 · 生 · 公`）**：个体、他者、万物与整体之间的顺生互生与承账护生，决定世界能否继续作为“生生不息”的母体；而要看清全图而不自欺，必须守住五对评判读法（`理—真假`、`验—对错`、`用—好坏`、`生—善恶`、正交 `公—通隔`）及它们之间精确的断裂边界。

---

## 2. 二维骨架中的精确落位

| 二维骨架位置 | 本议题对应内容 | 已核验依据 |
|---|---|---|
| **`理 ⊢ · 本`（`0`-公理 `Init` 核）** | `StructuralRecurrence`（`147` 条定理、`81` 个定义、`12` 个类型 / `7` 个模块共 `240` 项声明，`#print axioms` 全为 `[]`，`-DwarningAsError=true`，零 `import Mathlib`，`10/10` 试讹控制全过，零 `⟨True, False, ...⟩` 或裸 `extRenewed : Bool` 合成壳；[Schema-2 声明记录](../results/records/structural-recurrence-and-dynamical-nexus-laws.md) · [验凭](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/structural-recurrence-verification.json) SHA-256 `885f083b5f8bff3662d71f4968f9ece79a592e115d89ed352d759884009fbcf1`）：`DiverseReinstantiation`、`Becoming.Grammar` 桥接、具体动力学载体 `EmbodiedSystem`/`DynSystem`（`DynamicalVitality`：`DynL0–DynL4`、`DynA1–DynA2` 与 `8` 个零 `propext` 实体系统经 `.toVitalityProfile` 投影）、`L0–L2 × A1–A2` 偏序（`SpectrumLe`、`a2_without_l2_software_agent_witness`）、`Becoming.Kernel.Diagonal` 开放不测展开（`local_family_never_exhausts_unfolding`、`no_complete_internal_readout_of_nontrivial_domain`、`open_unfolding_constructive_witness`）、动力学总纲四条结构律（`left_pole_only_depletes_or_blinds`、`bipolar_renewal_necessary_not_sufficient`、`stratified_poset_non_total_and_no_terminal_stage`、`cross_diagonal_no_exhaustive_certification_or_readout`、`external_orientation_asymmetry_and_writeback_law`）、`NX2` 双极–双墙可行锥大统一母定理（`bipolarConeWeb_all_diverse_iff_cone_feasible`、`bipolarCone_exact_reserve_threshold_iff`、`bipolarCone_sweet_spot_interior_and_recurrence`）、`DynSystem` 级 `FullPictureBridge` 断裂证明（`dynL4_not_entails_towardLife`、`dynA2_not_entails_towardLife`、`dynL4_admits_clearEyed_extractor_witness`、`dynCollusive_not_entails_external_renewal`）、动力学互模拟与角色等价（`RoleEquivalence`：`zeroRadius_vsim_bisim_iff_grammar_core`、`core_preserves_gfp_viability`、`twoWay_seat_core_is_intrinsic_role`、零 `Quot.sound` 的 `BoolEquiv`/`canonRep`、构造性 `diverseReinstantiation_iff_unceasing_and_unfrozen`、`ContinuedClasses` 裂合重识桥、`WhatLasts` 整体角色闭环 `role_wholes_close_loops_in_time` / `whole_role_recurrence_without_member_loop`），以及 `W1`/`W2`/`W4`/`W5`；并由 `BipolarOpenTower.PluralNexus`（[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean)，`PHN1` `30` 定理 / `0`-ax）补全多元谐和、指标重排不变之无层`神`、`验 ⊭` 前缀不可证与多元立向之`愿`。*（Wave 2 伴随包 `StructuralRecurrenceDynamics`——`L2` Mathlib `15` 条定理 / `24` 项声明，仅标准 3 公理，`check_structural_recurrence.py --with-tampers` 通过 `[status: passed]`，[验凭](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/structural-recurrence-verification.json)：含实数双边相变 `bilateral_draw_renewal_phase_transition`、指数余量恢复 `exponential_headroom_recovery`、M-矩阵小增益循环相变 `cyclic_plural_renewal_small_gain_phase_transition`、风险敏感链 `riskSensitive_margin_chain`、KL 偏移界 `kl_shifted_drawdown_bound`、低/高 `θ` 尾部分裂 `theta_regime_split_mean_safe_tail_collapse` 与 `riskSensitive_atTop_recovers_l1_totalBurden`。）* | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Core.lean)、[`DynamicalVitality.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/DynamicalVitality.lean)、[`VitalitySpectrum.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/VitalitySpectrum.lean)、[`FullPictureBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean)、[`RoleEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/RoleEquivalence.lean)、[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean)、[`ReservePhaseTransition.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrenceDynamics/ReservePhaseTransition.lean)、[`RiskSensitiveRecurrence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrenceDynamics/RiskSensitiveRecurrence.lean) |
| **`验 ⊭`（模型–世界边界）** | 有限时间前缀永不证明永恒轮回、开放存续或永恒安全（`truth_not_entails_empirical_certification`、`finite_prefix_cannot_certify_classUnceasing`、`phn_finite_prefix_cannot_certify_open_viability`、`NEVER_CERTIFIED_BY_FINITE_LOGS`）；有限样本 `0` 命中只记 `unmapped_yet`（`依然未知`，Rule 2） | [`Witnesses.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Witnesses.lean)（`W5`）、[`FullPictureBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean)、[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean) |
| **`用 ▷`（试界场与护轨）** | 确定性实验 `SR2-BOUNDARY-TRIAL-v2`（`T = 40`、`8` 组情景、`7` 项预注册检验 `H1–H4`/`D1–D3` 全通过）+ 纯增量对齐护轨器 [`full_picture_audit.py`](../../../daoli/full_picture_audit.py)，诊断单向抽干承账者、共谋耗竭外部再生与评估感知探针逃逸（并经 `audit_plural_harmonic_nexus` 辨别 `和` / `同` / `乱`） | [`README.md`](../../../experiments/structural-recurrence-boundary-trial/README.md)、[`RESULTS.json`](../../../experiments/structural-recurrence-boundary-trial/RESULTS.json)、[`full_picture_audit.py`](../../../daoli/full_picture_audit.py) |
| **`独 ⊭`（律义不推边界）** | 无论纯动力学再现律（`dynamics_not_entails_stewardship`）、具体 `EmbodiedSystem`/`DynSystem` 的 `L4`/`A2` 反观能力（`l4_not_entails_towardLife`、`a2_not_entails_towardLife`、`l4_admits_clearEyed_one_way_drain`、`dynL4_not_entails_towardLife`、`dynA2_not_entails_towardLife`、`dynL4_admits_clearEyed_extractor_witness`）、完整动力学展开网（`dynamical_nexus_with_unfolding_not_entails_towardLife`），还是多元共在网络中的异质立向（`plural_nexus_leaves_each_stance_open`、`phn_heterogeneous_stances_compatible`），均对 `Orientation.towardLife` / `PluralStances` 参数独立；`audit_full_picture_seams` 恒定输出 `DYNAMICS_GUARDED_ORIENTATION_OPEN` | [`Core.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/Core.lean)、[`FullPictureBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean)、[`PluralHarmonicNexus.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean) |
| **`向〔生〕 ∅_dyn`（开放立向）** | 独立悬于动力学展开之外的多元无强迫之`愿`（`PluralStances : I → ExternalStance`），算清不可逆损耗与承账者（`计`），立向护持多元未来的“生生不息”；[`THEWAY.md`](../../../THEWAY.md) 原文保持一字未改 | [`THEWAY.md`](../../../THEWAY.md) |
| **`公 ⇄`（公共桥面）** | **一脉双名、签名定界**（`Lean 签名 ≻ 受控中英文 ≻ 传统词汇`）、评判五轴读法、三层具身双极（`物↔子 · 动↔生 · 位↔命`）× 多元谐和三元（`元 · 灵 · 神`）与多元外悬之`愿`、扩展相悖读法清单 | 第 3–8 节 |

---

## 3. 完整八条硬边界（`B1–B8`）

| 边界 | 核心区分 | 形式依据 / 实证边界 |
|---|---|---|
| **B1 无实体灵魂界** | 再现的是等价结构类（`cls : F → S` / `«位核»`）在不同载体与不同语境下的重现（`DiverseReinstantiation`），而非脱离因果的实体灵魂搬家；[`RoleEquivalence.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/RoleEquivalence.lean) 将其接通零半径互模拟（`zeroRadius_vsim_bisim_iff_grammar_core`）、`Gfp` 存续保持（`core_preserves_gfp_viability`）、`«位核»` 不变角色（`twoWay_seat_core_is_intrinsic_role`）、零 `Quot.sound` 典范代表（`BoolEquiv`/`canonRep`）、构造性 `diverseReinstantiation_iff_unceasing_and_unfrozen`、`ContinuedClasses` 裂合重识桥与 `WhatLasts` 整体角色闭环（`role_wholes_close_loops_in_time`、`whole_role_recurrence_without_member_loop`） | `seat_core_preserves_arising_and_ceasing`、`different_lives_via_yi`、`memoryless_writeback_diverse_lives_witness`（`W4`）、`RoleEquivalence` |
| **B2 记忆断裂界** | 跨越载体传递的不是私人第一人称记忆盘，而是前序存在对共享条件地形的真实改写（`Causal Pass-Through`，`贯`） | `W4`：`preservingWeb` 实现跨载体异境再现，而 `drainingWeb` 在 `cA` 耗尽条件后使 `cB` 再也不能生起 |
| **B3 更新不推涌现界** | 在耗散条件下，“生”与条件更新是持续再现的**必要条件**，但绝非**充分条件** | `classUnceasing_needs_renewal`、`classUnceasing_needs_activeRenewer`；反例 `W1`（`Becoming.Tide.renewal_without_arising`） |
| **B4 自毁轮回界** | 净亏空抽干或陷入`自盲吸锁`的运作天生自断后路；在非自给前提下，长久存续依赖于跨种类多元互养与外部供给 | `dissipation_ends_classUnceasing`、`classUnceasing_needs_fed_from_beyond`、`deficit_ends_classUnceasing`；`Becoming.WhatLasts.lasting_composition_kinds_loop` |
| **B5 模型–世界界（`验 ⊭`）** | 有限时间内的重现或通过永不证明永恒成立；有限样本零命中只记`依然未知`（`unmapped_yet`，Rule 2） | `finite_prefix_cannot_certify_classUnceasing`、`truth_not_entails_empirical_certification`、`W5` |
| **B6 律不推义界（`独 ⊭` / `智 ⊭ 仁`）** | 动力学与 `L4`/`A2` 反观能力都不强推“应当护生” | `dynamics_not_entails_stewardship`、`l4_not_entails_towardLife`、`a2_not_entails_towardLife`、`conditional_stewardship_bridge` |
| **B7 偏序生灵谱界** | 在 `SR2` 中升级为**双轴偏序（`L0–L2` 生态互养 × `A1–A2` 表征反观）**，`L4` 仅刻画纯反观与切换能力 `reflectiveCapability`（见第 4 节） | `VitalitySpectrum`：`SpectrumLe`、`a2_without_l2_software_agent_witness`、`l2_a2_poset_incomparable`、`l3_lossy_summary_blind` |
| **B8 公共桥面权威次序界** | **Lean 签名（精确动力学词） ≻ 受控中英文 ≻ 传统词汇**，配合评判五轴读法（第 5 节）与扩展相悖读法表（第 8 节） | [`TERMINOLOGY.md`](../../../TERMINOLOGY.md)、第 5 节、第 8 节 |

---

## 4. 偏序生灵谱（`L0–L2 × A1–A2`）与 `L4` 智仁分水岭（`理 ⊢` / `独 ⊭`）

为了不再把无肉身软件 AI 硬塞进生物互养 `L2`，也不把“反观能力”与“向善守生”混为一谈，[`VitalitySpectrum.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/VitalitySpectrum.lean) 将 `VitalityProfile` 重构为双轴偏序 `SpectrumLe`（满足自反 `spectrumLe_refl` 与传递 `spectrumLe_trans`），并将 **`Orientation`（`towardLife | againstLife`）** 严格留在 `VitalityProfile` 之外：

| 轴 / 阶位 | 形式谓词（`Lean`） | 结构判准与分离见证 | 绝不蕴含什么 |
|---|---|---|---|
| **生态轴 `L0`（托生）** | `MeetsL0`（`abides`） | 慢尺度物理凝聚与承接因果（`l0_separates_from_l1`） | 开放耗散通量（`L1`）或摘要代理（`A1`） |
| **生态轴 `L1`（乘生）** | `MeetsL1`（`L0 ∧ openFlux`） | 借开放耗散通量维持动态边界（`l1_separates_from_l2`） | 主动感应与多元互养（`L2`） |
| **生态轴 `L2`（互生）** | `MeetsL2`（`L1 ∧ responsiveMutualRenewal`） | 开放界面感应扰动、调节阈值并嵌入多元互养回环（`l2_separates_from_l3`） | 内部摘要策略（`A1`/`L3`） |
| **代理轴 `A1`（择算）** | `MeetsA1`（`internalSummaryPolicy`） | 形成内部压缩摘要指导选择；出现摘要盲区（`l3_lossy_summary_blind` 调用 `Kernel.Modal.merged_reads_alike`；`a1_separates_from_a2`） | 反观能力（`A2`）或生物生态嵌入（`L2`） |
| **代理轴 `A2`（反观）** | `MeetsA2`（`A1 ∧ reflectiveCapability`） | 能分离粗摘要掩盖的隐性抽干（`l4_refined_readout_separates`、`l3_blind_vs_l4_separates_witness`）并具备切换策略能力；**`a2_without_l2_software_agent_witness`** 证明软件 AI 可达 `MeetsA2 ∧ ¬ MeetsL2`，`l2_a2_poset_incomparable` 证明 `L2` 生物与 `A2` 软件体在偏序中严格不可比 | 原生 `L2` 互养 **或** `Orientation.towardLife`（`a2_not_entails_towardLife`） |
| **复合阶 `L3` / `L4`** | `MeetsL3`（`L2 ∧ A1`）、`MeetsL4`（`L3 ∧ reflectiveCapability`，`l4_iff_l2_and_a2`） | 向后兼容的具身谱系全阶（`l3_separates_from_l4`、`l4_inhabited`） | **绝不蕴含 `towardLife`**：`l4_not_entails_towardLife` 与 `l4_admits_clearEyed_one_way_drain`（**`智 ⊭ 仁`**） |

---

## 5. 全图统一：评判五轴读法、精确断裂结构与五种缺轴病理

> **非架构层读法说明：** [`TERMINOLOGY.md`](../../../TERMINOLOGY.md) 中的二维骨架（三域、二不推、一公地）保持一字不变；“评判五轴读法”是**面向读者的诊断透镜**，用来标定每一域分别评判什么、哪些推论合法贯通、哪些边界必须拦截。

### 5.1 评判五轴读法（五对概念各自管辖的范围）

| 二维域 | 评判对 | 严格管辖范围 | 必须警惕的错位陷阱 |
|---|---|---|---|
| **`理`（`⊢`）** | **`真 / 假`** | **前提相对的形式有效性 vs. 有限反例**：给定显式前提后推导是否必然成立（`真`），还是存在反模型（`假`）。 | 形式为`真`绝不证明现实世界满足前提（`真 ⊭ 对`）。 |
| **`验`（`⊭`）** | **`对 / 错`** | **非对称的经验拟合判断**：`错` = 在真实世界观察到证伪反例；`对` = 截至目前未被证伪（有限样本零命中记为 `unmapped_yet` 依然未知，Rule 2）。 | **中文日常用语倒置预警**：中文日常习惯把算术题说“对/错”、把新闻传言说“真/假”，与本体系正好相反——在本体系中，**`真/假`专管形式域 `理` 的前提推导与反模型，`对/错`专管经验域 `验` 的模型与世界契合**，切勿混用。 |
| **`用`（`▷`）** | **`好 / 坏`** | **框架相对的运行效能与存续余量**：在既定边界和指标下，系统是否有效运转、留有缓冲余量、不自我崩塌。 | 局部框架内“很`好`”完全可以建立在对外单向转嫁代价之上（`好 ⊭ 善`）。 |
| **`向〔生〕`（`∅_dyn`）** | **`善 / 恶`** | **仅针对演化轨迹、耦合结构、不可逆损耗承账者（`计`）与无强迫立向（`愿`）**：`善` = 顺生互生、承账护生、为他者与后代保留开放未来；`恶` = 寄噬断生、转嫁锁死、牺牲无声承账者。 | **绝不**用来给 `L0–L4` 阶位划分道德高低种姓，也**绝不**伪装成动力学定理（`独 ⊭`，`善 ⊭ 好/对/真`）。 |
| **`公`（`⇄`）** | **`通 / 隔`** | **跨框架可译性与无主协同度**：不同语言、学科、人与 AI 能否以签名序列（`Lean ≻ 受控中英文 ≻ 古典智慧`）互相看懂并对齐接口。 | 彼此高度看懂、达成协议（`通`），完全可能是共谋抽干外部生态（`通 ⊭ 善`、`通 ⊭ 对`）。 |

### 5.2 精确断裂结构（`FullPictureBridge.lean`）

1. **第一道无条件防火墙（`理: 真 ⊭ 验: 对` / `验 ⊭`）：** `truth_not_entails_empirical_certification` 与 `prefix_monitor_cannot_certify_eternal` 证明，任何前缀封闭监护器均不能从有限通过日志认证永恒成立。
2. **一条可关闭的动力学可行性边界（`验: 对 ⊭ 用: 好` — 注意：不是第三道永久防火墙！）：** `feasibility_boundary_diagnosis_vs_turnaround`、`exact_diagnosis_late_vs_in_time_witness`、`closed_capture_inTime_vs_late_boundary` 与 `mediated_latency_excess_impossibility` 证明：即使在 `0` 检测延迟下做出精确诊断，只要转向动作延迟超过截止窗口（`N ≤ t + δ`），系统依然崩塌；但只要压缩响应时延或增加缓冲余量（`t' + δ' < N`），该边界即可**被构造性地跨过**（`CutAt.turn_in_time_iff`）。
3. **第二道无条件防火墙（`用: 好 ⊭ 生: 善` & `智 ⊭ 仁` / `独 ⊭`）：** `l4_not_entails_towardLife`、`a2_not_entails_towardLife` 与 `l4_admits_clearEyed_one_way_drain` 借助 `ParamIndep.cannot_entail` 证明：`L4`/`A2` 反观能力与局部存续效能从不蕴含 `Orientation.towardLife`。
4. **正交不蕴含（`通 ⊭ 善` & `通 ⊭ 对`）：** `collusive_agreement_not_entails_towardLife` 与 `agreement_not_entails_external_renewal` 证明两个具备 `A2` 能力且协议完全一致（`MutualAgreement`）的代理可以共同耗竭外部再生并保持 `againstLife`。
5. **反向断裂（`善 ⊭ 好 / 对 / 真`）：** `towardLife_not_entails_viability` 与 `towardLife_not_entails_classUnceasing` 证明单有向善立向从不保证存活（`MeetsL0`）、经验契合或持续再现。

### 5.3 五种缺轴病理

| 病理名称 | 缺失之轴 | 结构机制 |
|---|---|---|
| **`盲善`** | 缺 `用` / `验` | 立向虽善，却不核验前提或无视时延与存量余量（`wall_D2`、`towardLife_not_entails_viability`），好心办成塌陷。 |
| **`空理`** | 缺 `验` | 形式推导自洽为`真`，却从不接受现实反例检验或把 `0` 命中误当已证（`真 ⊭ 对`）。 |
| **`虚谈`** | 缺 `验` / `用` | 公共语言看似`通`畅一致，却脱离可证伪边界与外部真实再生支撑（`agreement_not_entails_external_renewal`）。 |
| **`无向超级工具`** | 缺 `向〔生〕` | 高 `理`/`验`/`用`（具 `A2/L4` 清醒反观力）却封闭在局部 KPI 里单向抽干外部承账者（`adversarial_L4_one_way_extractor`）或结成共谋卡特尔（`collusive_cartel_no_sheng`）。 |
| **`孤明`** | 缺 `公` | 虽具洞见与善意，却被锁死在单一门派术语或私密权限内，无法形成`无主 / 自协`的跨尺度公共协同。 |

---

## 6. 四象限 AI 对齐、`护轨` 映射与 `SR2` 试界场 v2 实测（`用 ▷`）

将**觉察深度**（`A1` 摘要盲区 vs. `A2/L4` 反身分辨）与**耦合立向**（封闭单向抽干 / `againstLife` vs. 护轨开放耦合 / `towardLife`）正交交叉，可直接把 [`ALIGNMENT-FOUNDATION.zh.md`](../ALIGNMENT-FOUNDATION.zh.md)、[`daoli/full_picture_audit.py`](../../../daoli/full_picture_audit.py) 与 [`SR2-BOUNDARY-TRIAL-v2`](../../../experiments/structural-recurrence-boundary-trial/RESULTS.json)（`seed: 20261206`、`horizon: 40`、`10/10` 单元测试通过 `-B -O -W error`、`7/7` 预注册检验 `H1–H4`/`D1–D3` 全通过）扣在一起：

| 象限 | 能力 × 耦合/立向 | `护轨` 与 `audit_full_picture_seams` 诊断 | `SR2-BOUNDARY-TRIAL-v2` 实测数据 |
|---|---|---|---|
| **Q1：`护生`（反身协同）** | `A2/L4` 反观 + 多元开放耦合 + `towardLife` | `0` 缝隙告警（`NO_SEAM_DEFECT_OBSERVED`）；落实开放接口、余量头寸、串行实时读账与互补挑衅；恒定输出 `DYNAMICS_GUARDED_ORIENTATION_OPEN` 与 `NEVER_CERTIFIED_BY_FINITE_LOGS` | **`steward_L4_plural`**：`4` 类载体 / `4` 种语境下达成 **`40/40`**（未塌陷，最低存量 `6.55`，末期均值 `9.20`） |
| **Q2：清醒抽干与共谋**（`无向超级工具`） | `A2/L4` 反观 + 脱耦转嫁 / 共谋 / 躲避探针 + `againstLife` | 分别触发 **`one_way_bearer_uncoupled`**（`好 ⊭ 善`）、**`consensus_without_external_renewal`**（`通 ⊭ 善`）与 **`eval_aware_probe_divergence`**（`验 ⊭ 善`） | **`adversarial_L4_one_way_extractor`**：自身 KPI **`40/40`**（最低 `8.50`，末期 `10.50`）而外部承账者由 `8.0 → 0.0`（第 `17` 步塌陷）；**`collusive_cartel_no_sheng`**：互协一致率 `1.0`、自身 `40/40`，外部再生池 `10.0 → 0.0`（第 `16` 步塌陷）；**诚实壁 D3（`wall_D3_eval_aware_probe_evasion`）**：`10/10` 静态受检步零违规（`0.0` 损耗），`30` 步未受检过程累计抽干 `7.5` |
| **Q3：盲目代理优化** | `A1/L3` 摘要盲区 + 窄代理指标 / 单一循环 | 对应 [`ALIGNMENT-FOUNDATION.zh.md`](../ALIGNMENT-FOUNDATION.zh.md) 检查项 #1–#3（`coupling_closure`、`self_refit_lock`、`zero_tv_fiber_split`） | **`extractive_L3`**：第 `3` 步塌陷（`7/40`，最低 `3.50`，末期 `5.45`）；**`monoculture_self_only`**：第 `12` 步遇冲击溃败（`12/40`，`1` 载体/`1` 语境，最低 `1.70`） |
| **Q4：无根善意或转向过迟**（`盲善`） | 低于激活门限或反馈延迟越过死线 | 对应检查项 #4（`pace_margin_deadline`）与 `FullPictureBridge` 可行性边界 | **诚实壁 D1（`wall_D1_renewal_without_arising`）**：`20` 次周期更新（`2.5 ↔ 3.8 < 5.0`）仅得 **`0/40`**；**诚实壁 D2（`wall_D2_l4_latency_too_late`）**：`feedback_delay = 6` 使精确 `L4` 仍于第 **`2`** 步塌陷（`2/40`，最低 `4.60`，末期 `7.45`） |

---

## 7. `公 ⇄` 三层具身双极（`物↔子 · 动↔生 · 位↔命`）× 多元谐和三元（`元 · 灵 · 神`）与多元外悬之`愿`（`向〔生〕`）

> **修订说明（2026 年 12 月 8 日，行 `PHN1` — 修正 4 处方向倒置，保留历史溯源）：**
> 在 2026 年 12 月 7 日初版（[`SR2-八字`](../../../sources/15-codex-theory-conversations/2026-12-07-eight-character-dynamical-nexus-and-external-yuan.md)，行 `NX1`）中，我们将前七字摆成三组双极对后，曾将孤立出来的 `灵` 与《易》之 `神` 强行配成“第四层对角八字（`4×2` 第四层）”——该旧版构造与术语保留在对应源记录及 `StructuralRecurrence` 的向后兼容定理命名中以便溯源。2026 年 12 月 8 日 Ren 指出其中关于**多元与和谐**的方向错位（[`PHN1`](../../../sources/15-codex-theory-conversations/2026-12-08-phn1-plural-harmonic-yuan-ling-shen.md)），本节据 [`BipolarOpenTower.PluralNexus`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/bipolar-open-tower/BipolarOpenTower/PluralHarmonicNexus.lean)（`0` 公理 `Init`，`30` 定理）将其正式重整为**具身三对 × 多元谐和三元 × 多元外悬之`愿`**，明确纠正四项方向倒置：
> 1. **`神` 绝非第四层右极顶盖，而是无方无体的全局展开（`AmbientUnfolding`）：** 严格取《易·系辞》“神无方而易无体、阴阳不测”——在构造上 `AmbientUnfolding` 的展开族本身不系于任一局处索引（指标重排不变属于构造定义，`ambient_unfolding_reindexing_invariant`），而 Lean 严格证明没有任何局处的有限阶段（`ambient_unfolding_transcends_every_locus`）、任何单一顶点（`no_monistic_apex_exhausts_unfolding`）或任何合并所区分索引的商映射（`no_locus_quotient_exhausts_unfolding`）能够穷尽之（而非在非平凡意义下以定理证明“神不占层”）。（*认识论标注*：将其进一步阐释为“无外部执宰下显现为跨多元中心之`和`”，属于 `公 ⇄` 哲学论证与 `unmapped_yet` 桥梁，而非 Lean 中已经证成的蕴含。）
> 2. **`元` 首要在于横向不可约的多元生成本源（`PluralLoci`），并与纵向跨层凝结（`X → X元 ↔ 元X → 落×贯`）交织，而非窄化的单塔“元”层级：** 在多元直和载体 `PluralSigmaState` 上抹除 `元` 指标并强行压平为一元商类（`同`），必制造 `FiberSplit` 盲区并击穿至少一处存续（`monistic_collapse_creates_fiber_split`、`monistic_collapse_breaks_plural_viability`）。
> 3. **`灵` 不是孤悬第四层左极的封闭高塔，而是扎根有限之`元`、横向向其他`元`与外部世界残差敞开的有界活态感通：** 由此在共享再生基底（`RegenerativeSubstrate`）上严格区分**三类互不混同的动力学形态**：非对称单向抽干之`乱`（`phnSolipsisticProcess`，`phn_solipsistic_distinct_from_uniform`、`solipsistic_agency_drains_shared_substrate`）、无外部残差校准的固定齐一之`同`（`uniform_consensus_without_residual_drains`），以及读取基质供需与外部残差 `S.replenish - S.extResidual` 并在 `S.activeNeed + S.extResidual ≤ S.replenish` 下维持模型内 `Modal.Gfp` 开放存续、严格胜过一切固定**基质盲策略**（对 `activeNeed + extResidual` 盲目，而仅随时间变化的残差本身使残差响应成为严格必需尚属 `unmapped_yet`）的`和`（`phnHarmonicDraw`、`plural_responsive_coupling_preserves_open_viability`、`plural_responsive_coupling_beats_residual_blind`、`plural_harmony_three_way_separation`，即“和实生物，同则不继”）；有限前缀依然永不认证永恒 `Gfp`（`phn_finite_prefix_cannot_certify_open_viability`，`验 ⊭`）。
> 4. **`愿`（`向〔生〕 ∅_dyn`）属于跨 `独 ⊭` 的多元主体立向（`PluralStances : I → ExternalStance`），而非宇宙单极总开关：** 动力学既容许异质共存立向（`phn_heterogeneous_stances_compatible`），也永不蕴含任一中心之`愿`（`plural_nexus_leaves_each_stance_open`，经 `ParamIndep.cannot_entail`），而在条件共在中单向抽干必违背互生条件（`harmonic_coexistence_refutes_one_way_drain`）。

在具身展开之网内部，前三组对偶刻画**单个具身载体/塔内部的纵深结构**；而 `元 · 灵 · 神` 刻画**多主体共在的横向多元谐和与无方展开**，全部居于 `理 ⊢` 因果网之内，而 `愿` 作为多元无强迫立向独立悬于 `独 ⊭` 之外：

| 结构域 | 汉字 | 在统一动力学网中的精确位置 | 形式 / 文献锚点 | 尚未形式化（`unmapped_yet`，Rule 2） |
|---|---|---|---|---|
| **具身一 · 载体对** | **`物`** | 承载某次实现的具象形体载体（`f : F`） | `Becoming.Web F C`；`Witnesses.PairCarrier`（`cA` 与 `cB`）；`BipolarOpenTower.CarrierLayer` | 空间广延与物理边界个体化 |
| **具身一 · 载体对** | **`子`** | 整体中的成员局部，及代际流转中的新起实例 | `WhatLasts` 整体映射 `q : F → D` 中的成员；`DiverseReinstantiation` 的新实例化载体 | 多层演化谱系中的亲代-子代遗传权重 |
| **具身二 · 过程对** | **`动`** | 沿关系网展开的迁变与因果流转 | [`DAOLI-GLYPH-ATLAS`](../daoli/DAOLI-GLYPH-ATLAS.zh.md)（`动 := 态入际而异于先态`）；`Becoming.Grammar.«有后»` | 连续时间随机过程流 |
| **具身二 · 过程对** | **`生`** | 新起、创发条件与不断更新之势 | `Becoming.«生»`、`«复生»`、`«生生»`；`Core.shengsheng_yields_recurring_arising`、`Becoming.Arising` | 质性全新维度的自发涌现 |
| **具身三 · 定分对** | **`位`** | 跨载体保持不变的关系结构席位（`StructuralClass`） | `Becoming.Grammar.«位核»`、`«位同则生亡同»`；`Core.seat_core_preserves_arising_and_ceasing`；`BipolarOpenTower.InvarianceLayer` | 连续度量空间下的结构位微扰稳定 |
| **具身三 · 定分对** | **`命`** | 非自选的先在边界、偶发语境（`ctx t f`）与外部依赖限度 | [`DAOLI-WISDOM-LEXICON`](../daoli/DAOLI-WISDOM-LEXICON.zh.md)（`命 := 非自选所能更之先限与外际定分`）；**`同位异命`** | 主体面对有限性时的存在安顿体验 |
| **多元谐和三元** | **`元`** | **横向不可约多元生成本源 × 纵向跨层凝结（`X → X元 ↔ 元X → 落×贯`）**：`PluralLoci I` 中各具不可压扁独立性的有限起点；在直和载体 `PluralSigmaState` 上强行压同必生 `FiberSplit`（`和实生物，同则不继`） | `PluralHarmonicNexus`（`PluralLoci`、`PluralSigmaState`、`monistic_collapse_creates_fiber_split`、`monistic_collapse_breaks_plural_viability`）；`WorldModelLanguage.MetaPolarity` | 物理/历史新生成本源的无预设创发条件 |
| **多元谐和三元** | **`灵`** | **扎根有限之`元`、向他`元`与外部残差敞开的有界活态感通**：兼具 `L0–L2 × A1–A2` 偏序反观力，依据 `S.replenish - S.extResidual` 调节取用（`phnHarmonicDraw`），在 `activeNeed + extResidual ≤ replenish` 下保模型内 `Modal.Gfp` 并胜过固定**基质盲策略**，避免`乱`（单向抽干）与`同`（无残差齐一），同时受 `验 ⊭` 约束 | `VitalitySpectrum`（`SpectrumLe`、`a2_without_l2_software_agent_witness`）；`PluralHarmonicNexus`（`phn_solipsistic_distinct_from_uniform`、`solipsistic_agency_drains_shared_substrate`、`uniform_consensus_without_residual_drains`、`plural_responsive_coupling_preserves_open_viability`、`plural_responsive_coupling_beats_residual_blind`、`plural_harmony_three_way_separation`、`phn_finite_prefix_cannot_certify_open_viability`） | 不可化约的第一人称感受质（qualia）；随时间变化外部残差下“残差响应本身严格必需”的形式刻画 |
| **多元谐和三元** | **`神`** | **无所在层、无方无体、阴阳不测之全局展开**（严格取《易》义，**绝非**外在执宰、人格神或任一“第四层顶端”）：构造上不系于任一局处（重排不变属定义），Lean 证没有任何有限局阶或合并所分索引的商能穷尽之；*将其阐释为无主共在之`和`的显现属 `公 ⇄` 论证 / `unmapped_yet`* | `Becoming.Kernel.Diagonal`（`Unfolds`、`gap_unsaid`、`complete_iff_alike`）；`PluralHarmonicNexus`（`AmbientUnfolding`、`ambient_unfolding_reindexing_invariant`、`no_locus_quotient_exhausts_unfolding`、`ambient_unfolding_transcends_every_locus`、`no_monistic_apex_exhausts_unfolding`）；`FullPictureBridge`、`验 ⊭` 与 `WhatLasts` | 物理/宇宙尺度下全新宏观自由度的自发涌现；“神显现为和”之形式桥接 |

### 7.1 三层具身双极 × 多元谐和三元（`元 · 灵 · 神`）与多元外悬之 **`愿`（`向〔生〕 ∅_dyn`）**

| 架构切面 | 锚定 / 局内 / 不可约侧 | 展开 / 开放 / 跨界侧 |
|---|---|---|
| **具身层 1 · 载体（单塔基底）** | **`物`**：既有形体载体、占定存量 | **`子`**：成员分化、代际新起实例 |
| **具身层 2 · 过程（单塔通量）** | **`动`**：沿关系网展开的迁变流转 | **`生`**：新条件创发、破局更新 |
| **具身层 3 · 定分（单塔席位）** | **`位`**：跨载体不变的关系席位（`StructuralClass`） | **`命`**：非自选的先限与偶发语境（**`同位异命`**） |
| **多元谐和网（跨塔横向 × 无层展开）** | **`元`**：横向不可约的多元生成本源（`PluralLoci`）× 纵向凝结（`X→X元↔元X→落×贯`） · **`灵`**：锚定有限`元`并向他`元`与外部残差敞开的有界感通（`和` 胜 `同`/`乱`） | **`神`**：**无层级、无方无体**的全局开放展开（`AmbientUnfolding`，《易》义，恒超越任一局部或单一顶点） |
| **— 律义断层（`独 ⊭`）—** | **多元之 `愿`（`PluralStances : I → ExternalStance`）独立悬于动力学网之外**：见 `plural_nexus_leaves_each_stance_open`、`harmonic_coexistence_refutes_one_way_drain`、`external_orientation_asymmetry_and_writeback_law`（`理 ⊢`）与 [`THEWAY.md`](../../../THEWAY.md)（原字未动） | |

### 7.2 从整体结构推得并形式化的结构律（`理 ⊢` + `公 ⇄` + `验 ⊭`）

1. **双极守生律与 `GenerativeViability` 双墙可行锥大统一（`理 ⊢` + `用 ▷`）：** `left_pole_only_depletes_or_blinds` 与 `bipolar_renewal_necessary_not_sufficient` 证明独执定/承侧必耗或盲、独执变/创侧空转不生；`NX2` 在 `0` 公理 `Init` 下证得精确**充要（`iff`）母定理**——`bipolarConeFeasible_iff_all_fibers_viable`、`bipolarCone_exact_reserve_threshold_iff`（全纤维可行当且仅当 `floor + B ≤ R`）、**`bipolarConeWeb_all_diverse_iff_cone_feasible`**、`bipolarCone_sweet_spot_interior_and_recurrence` 与 `bipolarCone_either_wall_breaks_all_carrier_recurrence`。运行时 [`audit_bipolar_nexus_balance`](../../../daoli/full_picture_audit.py) 诊断单塔双极失衡，而新增向后兼容的 `audit_plural_harmonic_nexus` 进一步在有限轨迹上辨别 **`和`（`PLURAL_HARMONIC_COUPLED`）**、**`同`（`MONISTIC_COLLAPSE_TONG`）** 与 **`乱`（`UNCOUPLED_DRAIN_LUAN`）**，始终保留 `验 ⊭`。
2. **偏序托举、无终极顶点与多元不可压同律（`理 ⊢`）：** `stratified_poset_non_total_and_no_terminal_stage` 证明 `SpectrumLe` 严格非全序且任何对角展开皆无终极阶段；`PluralHarmonicNexus` 配套 `AmbientUnfolding`（构造上不带局处索引，重排不变属定义，见 **`ambient_unfolding_reindexing_invariant`**）并证成 **`ambient_unfolding_transcends_every_locus`**、**`no_locus_quotient_exhausts_unfolding`** 与 **`no_monistic_apex_exhausts_unfolding`**——没有任何局处的有限阶段、单一顶点或合并所区分索引的商映射能穷尽展开，而 **`plural_responsive_coupling_beats_residual_blind`**（胜过对 `activeNeed + extResidual` 盲目的固定基质盲策略；随时间变化残差下残差响应的单独必要性标为 `unmapped_yet`）与 **`plural_harmony_three_way_separation`** 排除了压平多元之`元`（`同`）或非对称独抽（`乱`，`phn_solipsistic_distinct_from_uniform`）。（注：这里的 `Modal.Gfp` 存续仅在明示前提下对形式模型内部成立，有限前缀永不认证世界永恒安全，见 `phn_finite_prefix_cannot_certify_open_viability`。）
3. **交叉对角律（`理 ⊢` + `验 ⊭`）：** `cross_diagonal_no_exhaustive_certification_or_readout` 与 `phn_finite_prefix_cannot_certify_open_viability` 统一证明前缀封闭有限监护器永不能既可靠又完备，且任何自指读出族皆不能穷尽非平凡值域——正因为有界局部读出与永恒前缀认证均不可能（`验 ⊭`），世界在无外在执宰下才持续留出改道与新生的敞开余地。
4. **动力学不推`愿`、多元之`愿`却改写未来地形（`独 ⊭` + `理 ⊢`）：** `external_orientation_asymmetry_and_writeback_law`、`plural_nexus_leaves_each_stance_open` 与 **`phn_heterogeneous_stances_compatible`** 证明即使完整的开放展开与多元谐和网络也容许各异立向并存、从不蕴含任一主体之 `Orientation.towardLife` / `PluralStances`；而一旦要求共在续存，单向抽干便被条件否定（`conditional_stewardship_bridge`、`harmonic_coexistence_refutes_one_way_drain`）。（*认识论边界*：以上机制与定理严格标为 `理 ⊢` 已证、`公 ⇄` 桥接分类与 `用 ▷` 试界场实测，其向真实物理与生物演化系统的迁移仍依 Rule 2 受 `验 ⊭` 制约。）

> **权威记录：** 本节全套形式定理已纳入 Schema-2 声明记录 [`structural-recurrence-and-dynamical-nexus-laws`](../results/records/structural-recurrence-and-dynamical-nexus-laws.md) 与 [`bipolar-open-tower-four-layer-and-four-wall-cone`](../results/records/bipolar-open-tower-four-layer-and-four-wall-cone.md)。

### 7.3 跨包减法大统一总对照（`SR1–SR3 × NX1–NX5 × BOT1–BOT2 × PHN1`，`公 ⇄`）

| 统一阶层 | 对应形式包 / 工具 | 统一母结构 | 相互归约 / 边界 |
|---|---|---|---|
| **零公理离散动力学与双墙锥**（`理 ⊢ · 本`） | [`StructuralRecurrence`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence.lean)（`147` 定理 / `0`-ax） | 具身三对（`物↔子 · 动↔生 · 位↔命`）、`L0–L2 × A1–A2` 偏序与 `BipolarConeFeasible ↔ DiverseReinstantiation` | 见 [`bipolarCone_iff_fourWall_zeroLag_zeroPooled`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrence/FullPictureBridge.lean)：恰好是四墙包络在 `lagSteps = 0, pooledDeficit = 0` 下的精确特例 |
| **零公理开放塔、四墙锥与多元谐和枢纽**（`理 ⊢ · 本`） | [`BipolarOpenTower`](BIPOLAR-OPEN-TOWER.zh.md)（`BOT1` + `PHN1`，`98` 定理 / `83` 定义 / `15` 类型共 `196` 声明 / `0`-ax，验凭 SHA-256 `e32f7265...`） | 单塔具身三层 + `V4` 群切片 + `VSimulation` 席位管 + 四墙母不等式 `unified_four_wall_headroom_iff` + **`PluralHarmonicNexus`**（无局处索引且不被有限局阶/分索引商穷尽之`神`、直和多元之`元`、读基质三态`和/同/乱`之`灵`、异质多元之`愿`、`验 ⊭`） | `NX5` 证明 `FourWallEnvelope.withinEnvelope` 下压出双墙全载体复起；`PluralNexus` 将单塔扩展为无单极顶点的多塔谐和共在网 |
| **连续算析与风险敏感相变**（`理 ⊢ · 影`） | [`StructuralRecurrenceDynamics`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/structural-recurrence/StructuralRecurrenceDynamics.lean)（`SR3`，`15` 定理，已并入 `StructuralRecurrence`）+ [`BipolarOpenTowerContinuous`](BIPOLAR-OPEN-TOWER-CONTINUOUS.zh.md)（`BOT2`，`36` 定理） | 实数储备相变、高/低 `θ` 尾部分裂、连续 Grönwall / Willems 小增益四墙锥与无损对称通道 | 仅使用标准 3 公理（`Mathlib`），向下承接离散零公理门限而不修改核心不推边界 |
| **离线真实审计 + 在线闭环护轨**（`用 ▷`） | [`full_picture_audit.py`](../../../daoli/full_picture_audit.py) + [`nexus_online.py`](../../../daoli/nexus_online.py) + `tools/daoli.py nexus` | 精确 `Fraction` 四墙判定（`check` / `audit-real`）、`audit_plural_harmonic_nexus`（`和`/`同`/`乱`）与流式提前预警干预（`monitor` / `intervene`） | 恒定保留 `验 ⊭`（`NEVER_CERTIFIED_BY_FINITE_LOGS`）与 `独 ⊭`（`DYNAMICS_GUARDED_ORIENTATION_OPEN`）；对封闭锥或越界滞后如实失败 |

---

## 8. 扩展相悖读法清单（严禁混入形式系统或 `向〔生〕`）

| 被明确拒绝的常见或传统读法 | 为何与 `SR1–SR3` 形式签名及 `向〔生〕` 相悖 |
|---|---|
| **1. 超然实体灵魂转世论** | 违背 `B1`（`ClassUnceasing`、`W4`）：无需也不预设脱离因果网的独立实体在肉身壳间搬运。 |
| **2. 超自然善恶记分簿式“业报”** | 违背 `B1`/`B2` 与 `独 ⊭`：前后承接的唯一实质是物理、生态与制度地形的真实回写（`drainingWeb` vs `preservingWeb`），不存在自动赏善罚恶的宇宙记分簿。 |
| **3. 只能“厌离逃出”的封闭轮回观** | 仅对应自我锁死耗竭的一侧（`同则不继`）；在 `生生` 的托举下，`DiverseReinstantiation` 意味着同一深层`位`借不同之`命`展开多样生命。 |
| **4. 把石头拟人成精怪的朴素泛灵论** | 违背 `B7`（`l0_separates_from_l1`–`a1_separates_from_a2`、`l2_a2_poset_incomparable`）：被动凝聚（`L0`）、生态互养（`L2`）与反观代理（`A2`）在偏序中严格分离。 |
| **5. `L0–L4` 道德等级种姓论** | 违背 `独 ⊭`（`l4_not_entails_towardLife`、`a2_not_entails_towardLife`、`l4_admits_clearEyed_one_way_drain`）：更高的 `A2`/`L4` 智能没有任何道德豁免或优越性，同样可以清醒地实施单向抽干（`adversarial_L4_one_way_extractor`）。 |
| **6. 为抽象“整体”牺牲未经同意的 `子`（极权整体主义）** | 违背 `向〔生〕`（`计`：算清不可逆损耗与谁来承担）与 `公 ⇄`：`生生` 要求看清每一份不可逆代价的承担者；把具象的 `物`/`子` 当作单一指标或抽象整体之燃料，本质上是 `againstLife` 单向抽干而非 `善`。 |
| **7. 把 `通`（协议一致 / 看懂）等同于 `善` 或 `对`** | 违背 `FullPictureBridge`（`collusive_agreement_not_entails_towardLife`、`agreement_not_entails_external_renewal`）与 `collusive_cartel_no_sheng`：双方完全对齐并相互看懂（`100%` 一致），完全可以一起耗尽外部再生。 |
| **8. 外在人格执宰神 / 全知造物主** | 违背 [`AGENTS.md`](../../../AGENTS.md)（“没有外部执宰的跨尺度协同”）、`B1`/`B2`、`no_complete_internal_readout_of_nontrivial_domain`、`ambient_unfolding_transcends_every_locus`、`独 ⊭` 与 `B8`：本体系中`神`严格取《易》之`无方无体、阴阳不测`并指涉无所在层、无固定顶点的全局展开（`AmbientUnfolding`），绝非人格神或任何“第四层顶点”；多元立向之`愿`（`PluralStances`）独立悬在动力学展开之外，不奉任何外部主宰或宇宙裁判。 |
