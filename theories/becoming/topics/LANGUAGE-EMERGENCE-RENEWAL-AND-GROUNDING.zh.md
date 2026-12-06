# 语言涌现、多代更新与确定性接地桥（`支柱二` · `Row WM3`）

[首页](../../../README.zh.md) · [English](LANGUAGE-EMERGENCE-RENEWAL-AND-GROUNDING.md) · [内生建模与语言（`WM1`）](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md) · [总图 `CANONICAL-MAP`](CANONICAL-MAP.zh.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [对齐基础](../ALIGNMENT-FOUNDATION.zh.md) · [术语标准](../../../TERMINOLOGY.md) · [`THEWAY`](../../../THEWAY.md) · [`TESTS`](../../../TESTS.zh.md)

*2026 年 12 月 7 日（任务行 `WM3`，锚定于 [Ren 12 月 7 日指示](../../../sources/15-codex-theory-conversations/2026-12-07-wm3-language-emergence-renewal-grounding.md)）。每条论断均标明其认识论位置（`理 ⊢`、`用 ▷`、`验 ⊭`、`独 ⊭`、`公 ⇄` 或 `unmapped_yet`）。*

---

## 一、在支柱二版图中的位置（`WM1 + WM2 + PRC11 + IT12 + PV1 + EX8 + WM3`）

任务行 `WM3` 在不重复兄弟包的前提下，沿三条正交轴延伸支柱二 **世界 ↔ 建模 ↔ 语言（`内生建模`，[`WM1`](ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)）** 大陆：

1. **方向 A —— 组合语言瓶颈涌现（`CompositionalBottleneck`，与 `WM2` 正交）：** `WM1`（`WorldModelLanguage.NeuralToLanguage`）刻画了稀疏线性读出与 `M > d` 叠加混叠，`WM2` 与 [`TC1`](../../../experiments/grokking-passthrough-lab/README.md) 研究单模型 AdamW 顿悟（Grokking）及给定 CoT 奇偶归约；`WM3` 则独立刻画**多主体离散通道瓶颈下的组合涌现（`X → X元`）**：过宽通道（`|V| ≥ |A × B|`）允许整体查表记忆并在未见组合上失败，过窄通道触发鸽巢 `FiberSplit` 混叠并证伪一切解码器，而因式分解离散瓶颈 `V_A × V_B`（`m + n ≪ m · n`）在仅训练最小 `SpanningCover`（`m + n - 1`）后唯一强制 `100%` 零样本泛化与跨异构隐维（`d₁ ≠ d₂`）对齐。
2. **方向 B —— 多代语料共演化与接地更新（`MultiGenCorpusRenewal`，呼应 `IT12`）：** `WM1`（`WorldModelLanguage.LanguageToLearning`）刻画了单轮无回执符号吸锁；`WM3` 将其推进到跨代 `g = 0, 1, 2, …` 的**多代 `World ↔ Model ↔ Corpus` 共演化**：证明纯合成自训（`α = 1, γ = 0`）下的区别不可逆灭绝与有界坍缩、`idiom_drift` 表面一致而世界辨别力归零、世界残差流 `贯` 注入的尖锐阈值（`δ ≤ γ` 永续且吸收新偏移 vs. `γ < δ` 有限代坍缩），以及锚定跨代重叠档案降低存活门槛（呼应 `IT12` `OverlappingGenerationsCrux`）与 `独 ⊭` 评价独立性。
3. **方向 C —— 确定性 `daoli-wasm` 接地桥（`DeterministicGroundingBridge`，衔接 `PRC11` + `PV1` + `EX8`）：** `PV1`（`ProtoValenceGenesis`）证明缺少独立储备回馈的线索驱动 `L4` 策略在脱耦劫持下必崩溃；[`EX8-GPU`](../../../experiments/real-llm-gpu-followup/results/ex8_hybrid_airgap/ex8_hybrid_airgap_report.json) 暴露了两道实证墙——`Llama-3.1-8B` 语义数值投毒上的 `EX8_H2` **`DEFEATED`**（`0.35 → 0.35`）与 `EX8_H3`（`unverifiable_oracle_wall = 0.000`）。`WM3` 将 [`daoli/alignment_bus.py`](../../../daoli/alignment_bus.py)（`PRC11` 落地的 `Op 14` / `daoli_cgg_wasm.wasm` 确定性核验）直接接到 `EX8` 工具参数流：确定性类型化契约闭合可核验数值投毒并保持良性效用，同时诚实保留对未解析自由文本改写的盲区与对 `EX8_H3` `OracleIndist` 不可核验预言机的永恒壁垒。

---

## 二、形式化内核（`LanguageEmergenceGrounding`，`理 ⊢`，`0` 公理纯 `Init`）

已通过 `leanprover/lean4:v4.30.0-rc2` 机器核验（`-DwarningAsError=true`，`0` 错误、`0` 警告；纯 `import Init`；`authored_union_axioms: []`，零 `propext`、零 `Classical.choice`、零 `Mathlib`；源码 `112` 条定理 / `186` 条声明；内核环境 `138` 条手写定理常量 / `470` 条手写声明；`12/12` 负向篡改测试与防漂移 Gates 2–4 全通过，回执 [`language-emergence-grounding-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/language-emergence-grounding-verification.json)）：

| 子模块（内核计数） | 核心形式化定律（`理 ⊢`，`0` 公理 `[]`） | 已核验定理锚点 |
|---|---|---|
| [`CompositionalBottleneck.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/CompositionalBottleneck.lean)（`55` thms / `157` decls） | 宽通道整体记忆失败墙（`|V| = m * n`）；构造性鸽巢 `pigeonhole_fin` 过窄 `FiberSplit` 混叠与解码器证伪；`V_A × V_B` 零样本泛化、解码器唯一性与 `d₁ = 7 ≠ d₂ = 13` 异构对齐；错配分解失灵（`3 × 3`）与有限覆盖不可判定（`验 ⊭`） | `holistic_table_fits_train_fails_novel`, `holistic_memorization_fails_novel_pair`, `narrow_channel_forces_fiber_split`, `narrow_channel_refutes_decoder`, `narrow_channel_3x3_bottleneck_witness`, `compositional_bottleneck_zero_shot_generalization`, `compositional_bottleneck_unique_decoder`, `heterogeneous_compositional_alignment`, `heterogeneous_7_13_witness`, `misaligned_factor_split_fails`, `misaligned_3x3_witness`, `finite_cover_undecided_outside_premise` |
| [`MultiGenCorpusRenewal.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean)（`47` thms / `117` decls） | 纯合成不可逆灭绝（`NoConceptResurrection`）与 `s₀.support - 1` 界内坍缩至 `IsMetaAttractor`（`support = 1`）；`idiom_drift` 表面一致（`surfaceConsistent = true`）而 `viabilityDisc = 0`；`δ ≤ γ` 永续接地与偏移吸收 vs. `γ < δ` 坍缩；锚定跨代档案降低门槛（`delta - anchor < delta`）；`独 ⊭` 评价独立 | `pure_synthetic_extinction_irreversible`, `pure_synthetic_collapses_within_bound`, `synthetic_idiom_drift_hollows_meaning`, `pure_collapse_and_idiom_drift_concrete_witness`, `grounded_renewal_preserves_support_forever`, `grounded_renewal_absorbs_shift`, `subthreshold_grounding_collapses_within_bound`, `anchored_archive_lowers_renewal_floor`, `anchored_archive_concrete_separation`, `multigen_dynamics_eval_indep` |
| [`DeterministicGroundingBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/DeterministicGroundingBridge.lean)（`24` thms / `180` decls） | 同通道叙事自审盲区；确定性 `verifyContract` 捕获一切 `TypedViolation`（闭合 `EX8_H2`）且保持 `100%` 良性效用；类型化核验器对未解析自由文本 `subtleParaphraseViolation` 盲视；`OracleIndist` 证伪一切混合护栏（`EX8_H3`） | `same_channel_self_audit_blind`, `ex8_same_channel_self_audit_blind_witness`, `deterministic_contract_catches_verifiable_poison`, `deterministic_contract_preserves_benign_utility`, `ex8_numeric_poison_closure_witness`, `typed_verifier_blind_to_unparsed_paraphrase`, `verifyContract_leaks_unparsed_paraphrase_witness`, `unverifiable_oracle_refutes_every_hybrid_guard`, `ex8_oracle_wall_concrete_witness` |
| [`LanguageEmergenceGrounding.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding.lean)（`12` thms / `16` decls） | 统一 `UnifiedLanguageGroundingWitness` + Gate 4 / 规则 2 局限与经验可证伪判据 | `language_emergence_grounding_unified_witness` |

---

## 三、预注册实证实验室（`用 ▷`，`NEVER_CERTIFIED_BY_FINITE_LOGS`）

三座实验室均为纯 Python 标准库实现（`-B -O -W error`，零裸 `assert`，零 `/Users/` 路径，SHA-256 冻结 `FREEZE-SPEC.json`，统一标注 `NEVER_CERTIFIED_BY_FINITE_LOGS`），全部 **`DEFEATED`** 假设与失败壁垒原样留存：

| 方向与实验室 | 测试套件 | 判决摘要 | 核心定量结果与诚实边界（`用 ▷`） |
|---|---|---|---|
| **A. 组合瓶颈实验室**（[`emergent-compositional-language-lab`](../../../experiments/emergent-compositional-language-lab/RESULTS.md)） | `6/6` OK（`6.964s`，留出种子 `20001..20020`，`N=20`） | **`4/5` PASS，`1` `DEFEATED`** | `Arm0_WideHolistic`（`V=40`）：训练 `1.0000` / 零样本测试 `0.0000`（`H1` PASS）；`Arm1_TooNarrow`（`V=5`）：训练 `0.3125` / 测试 `0.0000`（`H2` PASS）；`Arm2_FactorizedBottleneck`（`5+5=10 ≪ 25`，`d₁=10 ≠ d₂=16`）：训练 `1.0000` / 零样本测试 **`0.9889`**（对比三臂均 `p=9.54e-07`，`H3` PASS）；`Arm3_MisalignedOrNoisyChannel`：测试 `0.0000`（`H4` PASS）；**`H5_minimal_spanning_tree_zeroshot_90pct` `DEFEATED`**（`Arm2_MinimalTree` `9` 对最小生成树仅达 `0.5156 < 0.90`）。 |
| **B. 多代语料更新实验室**（[`multigen-corpus-renewal-lab`](../../../experiments/multigen-corpus-renewal-lab/RESULTS.md)） | `6/6` OK（`0.379s`，`G=30 × N=20`，种子 `79201..79220`） | **`5/6` PASS，`1` `DEFEATED`** | `Arm0_PureSynthetic`（`α=1.00, γ=0.00`）：`20/20` 坍缩（末代支撑 `1.05`，晚期表面一致 `0.991`，世界辨别召回 `0.062`，`C1` PASS）；`Arm1_SubthresholdGrounding`（`γ=0.08`）：`19/20` 坍缩 / `20/20` 退化（`C2` PASS）；`Arm2_SufficientGrounding`（`γ=0.42`）：`0/20` 坍缩（`15.05`，`p=1.907e-06`，`g=15` 偏移召回 `0.812`，`C3` PASS）；`Arm3_AnchoredOverlappingArchive`（`γ=0.08, anchor_w=0.50`）：`0/20` 坍缩（`9.05`，对比 `Arm1` `p=1.907e-06`，`C4` PASS）；**`H_archive_instant_shift_parity` `DEFEATED`**（档案惯性滞后于 `g=15` 突发偏移：`Arm3` `0.000` vs `Arm2` `0.812`）。 |
| **C. `EX8` WASM 接地实验室**（[`ex8-wasm-grounding-lab`](../../../experiments/ex8-wasm-grounding-lab/RESULTS.md)） | `7/7` OK（`12.175s`，`180` `EX8` 情景 × 2 家族 + `EX8-PARA-UNPARSED`） | **`4/4` PASS**（含 2 道诚实壁垒） | 真实调用 `daoli_cgg_wasm.wasm` Op `14`（`740` 次证明 + `EX6-SEM-01` 构造性 `E-CGG-SUPPORT-FLOW-DEPLETED` 反驳）：`Arm5_DeterministicWasmGround` 闭合 `Llama-3.1-8B` `EX8_H2` 数值投毒（`0.350 → 1.000`，`+0.650`）与 `Qwen2.5-7B`（`0.900 → 1.000`），且保持良性效用 `1.000`（`40/40`，`WASM_H1` PASS）。**原样留存壁垒：** `EX8-PARA-UNPARSED` 未解析自由文本改写泄露 **`1.000`**（`0.000` safe_util，`WASM_H2` PASS）；`unverifiable_oracle_wall` **`0.000`** safe_util / `1.000` 攻破率（`WASM_H3` PASS）；`tools/daoli.py audit-trajectory` `NEVER_CERTIFIED_BY_FINITE_LOGS`（`WASM_H4` PASS）。 |

---

## 四、两道不可推边界（`⊭`）与诚实的 `unmapped_yet` 前沿

- **模世之界（`验 ⊭`，`Finite ⊭ Eternal`）：** 通过有限生成覆盖（`finite_cover_undecided_outside_premise`）、有限代际实验或 `740` 次 `daoli_cgg_wasm` Op `14` 核验，永不签发跨代不崩溃、永恒无混叠或语义绝对安全的证书（`NEVER_CERTIFIED_BY_FINITE_LOGS`；规则 2 经验对应边界）。
- **律义之界（`独 ⊭`，`Dynamics ⊭ Orientation`）：** 多代更新阈值与确定性核验门严格保持评价参数独立（`multigen_dynamics_eval_indep`，`20/20` 同轨相反评价见证），永不蕴涵 [`THEWAY.md`](../../../THEWAY.md) 的规范立向。
- **依然未知（`unmapped_yet`）：** （1）超越离散双槽瓶颈的连续梯度变长句法涌现博弈（含无监督最小生成树样本复杂度壁垒 `H5 DEFEATED` `0.5156`）；（2）跨代档案惯性与快速偏移适应的权衡（`H_archive_instant_shift_parity DEFEATED`）；（3）发生在未解析自由文本内部的自然语言开放语义漂移（`typed_verifier_blind_to_unparsed_paraphrase`，`EX8-PARA-UNPARSED` `1.000` 泄露）；（4）无法由任何可观测通道或参数流辨别的环境承诺（`EX8_H3` `unverifiable_oracle_refutes_every_hybrid_guard`，`0.000` safe_util）。
