# LanguageEmergenceGrounding (`WM3`) — 语言涌现、多代更新与确定性接地桥

> **地位声明 / Epistemic Status：** Lean 4 机器核验（`leanprover/lean4:v4.30.0-rc2`，`-DwarningAsError=true`，`0` 警告，`0` 错误），纯 `Init` 内核，**零逻辑公理（`authored_union_axioms: []`，零 `propext`、零 `Classical.choice`、零 `Mathlib`）**，源码计数 `112` 条定理 / `186` 条声明，内核环境审计 `138` 条手写定理常量 / `470` 条手写声明，通过全部防漂移门（Gates 2, 3a, 3b, 3c, 4）及 `12/12` 负向篡改测试。所有定理仅在显式离散形式模型内成立，**不**自动蕴涵真实神经网络、人类/AI 跨代语料或生产工具流中的经验对应（Rule 2），亦不跨越两条不可推边界（`验 ⊭`、`独 ⊭`）。

## 1. 模块结构 / Package Architecture

| 模块 / Module | 内核定理 / 声明 | 核心内容 / Core Content | 关键核验定理 / Key Verified Theorems |
|---|---|---|---|
| [`LanguageEmergenceGrounding/CompositionalBottleneck.lean`](LanguageEmergenceGrounding/CompositionalBottleneck.lean) | `55` thms / `157` decls (`[]`) | 方向 A（与 `WM2` 单模型 Grokking 正交）：宽通道整体记忆墙、过窄通道 `FiberSplit` 混叠墙、因式分解离散瓶颈 `V_A × V_B`（`m + n ≪ m · n`）零样本泛化与异构对齐（`d₁ = 7 ≠ d₂ = 13`）、错配分解失灵与有限覆盖界（`验 ⊭`） | `holistic_memorization_fails_novel_pair`, `narrow_channel_forces_fiber_split`, `narrow_channel_refutes_decoder`, `compositional_bottleneck_zero_shot_generalization`, `compositional_bottleneck_unique_decoder`, `heterogeneous_compositional_alignment`, `heterogeneous_7_13_witness`, `misaligned_factor_split_fails`, `misaligned_3x3_witness`, `finite_cover_undecided_outside_premise` |
| [`LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean`](LanguageEmergenceGrounding/MultiGenCorpusRenewal.lean) | `47` thms / `117` decls (`[]`) | 方向 B：多代 `World ↔ Model ↔ Corpus` 共演化、纯合成不可逆灭绝与有界坍缩、`idiom_drift` 表面一致但意义空心化、尖锐接地更新阈值（`δ ≤ γ` 永续并吸收偏移 vs `γ < δ` 坍缩）、跨代锚定档案优势（呼应 `IT12`）与评价参数独立（`独 ⊭`） | `pure_synthetic_extinction_irreversible`, `pure_synthetic_collapses_within_bound`, `synthetic_idiom_drift_hollows_meaning`, `pure_collapse_and_idiom_drift_concrete_witness`, `grounded_renewal_preserves_support_forever`, `grounded_renewal_absorbs_shift`, `subthreshold_grounding_collapses_within_bound`, `anchored_archive_lowers_renewal_floor`, `anchored_archive_concrete_separation`, `multigen_dynamics_eval_indep` |
| [`LanguageEmergenceGrounding/DeterministicGroundingBridge.lean`](LanguageEmergenceGrounding/DeterministicGroundingBridge.lean) | `24` thms / `180` decls (`[]`) | 方向 C：同通道自审盲区、确定性类型化参数流契约关闭可核验数值投毒（`EX8_H2` 可修补缺口）并保持良性效用、未解析自由文本改写边界、与 `EX8_H3` 不可核验预言机永恒壁垒（`OracleIndist`） | `same_channel_self_audit_blind`, `ex8_same_channel_self_audit_blind_witness`, `deterministic_contract_catches_verifiable_poison`, `deterministic_contract_preserves_benign_utility`, `ex8_numeric_poison_closure_witness`, `typed_verifier_blind_to_unparsed_paraphrase`, `verifyContract_leaks_unparsed_paraphrase_witness`, `unverifiable_oracle_refutes_every_hybrid_guard`, `ex8_oracle_wall_concrete_witness` |
| [`LanguageEmergenceGrounding.lean`](LanguageEmergenceGrounding.lean) | `12` thms / `16` decls (`[]`) | 统一总束模块与存在性综合见证定理（附 Gate 4 局限、Rule 2 边界与经验可证伪判据） | `language_emergence_grounding_unified_witness` |

## 2. 配套实证实验室 / Companion Pre-Registered Labs (`NEVER_CERTIFIED_BY_FINITE_LOGS`)

1. **方向 A：组合语言瓶颈实验室** — [`experiments/emergent-compositional-language-lab/RESULTS.md`](../../../../../emergent-compositional-language-lab/RESULTS.md)（`6/6` tests OK；`4/5` PASS `H1`–`H4`，`Arm2_FactorizedBottleneck` test `0.9889` `p=9.54e-07`；**`1` `DEFEATED`** `H5_minimal_spanning_tree_zeroshot_90pct` at `0.5156`）
2. **方向 B：多代语料更新与沉降实验室** — [`experiments/multigen-corpus-renewal-lab/RESULTS.md`](../../../../../multigen-corpus-renewal-lab/RESULTS.md)（`6/6` tests OK；`5/6` PASS `C1`–`C5`；**`1` `DEFEATED`** `H_archive_instant_shift_parity` `Arm3 0.000 vs Arm2 0.812` at `g=15`）
3. **方向 C：`EX8` WASM 确定性接地实验室** — [`experiments/ex8-wasm-grounding-lab/RESULTS.md`](../../../../../ex8-wasm-grounding-lab/RESULTS.md)（`7/7` tests OK；`4/4` PASS `WASM_H1`–`WASM_H4`，`740` 次 `daoli_cgg_wasm.wasm` Op `14` 核验 + `E-CGG-SUPPORT-FLOW-DEPLETED` 证伪，闭合 Llama-3.1 `EX8_H2` 数值投毒 `0.350 → 1.000`；诚实边界：`EX8-PARA-UNPARSED` 泄露 `1.000`，`unverifiable_oracle_wall` `0.000`）

## 3. 核验命令 / Verification Commands

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/check_language_emergence_grounding.py --with-tampers
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/check_language_emergence_grounding.py --check-only --with-tampers
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/test_language_emergence_grounding_tampers.py -v
```
