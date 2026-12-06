# ProtoValenceGenesis (`PV1`) — 从物理维续到原生价值与内生偏序

> **地位声明 / Epistemic Status：** Lean 4 机器核验（`leanprover/lean4:v4.30.0-rc2`，`-DwarningAsError=true`），纯 `Init` + 预建 `Becoming.*` 内核，**零逻辑公理（`authored_union_axioms: []`，零 `propext`、零 `Classical.choice`、零 `Mathlib`）**，通过全部防漂移门（Gates 2, 3a, 3b, 3c, 4）及负向篡改测试。所有定理仅在显式离散形式模型内成立，**不**自动蕴涵真实生物体或部署 AI 系统的经验对应（Rule 2），亦不跨越两条不可推边界（`验 ⊭`、`独 ⊭`）。

## 1. 模块结构 / Package Architecture

| 模块 / Module | 核心内容 / Core Content | 关键核验定理 / Key Verified Theorems |
|---|---|---|
| [`ProtoValenceGenesis/AutopoieticLadder.lean`](ProtoValenceGenesis/AutopoieticLadder.lean) | `L0` 石头（被动维续）、`L1` 火焰（耗散无分支）、`L2` 恒温器（外部设定点与自耦合脱钩，`Becoming.Blanket.Blanketed`）、`L3` 自创生反射（主动控制 + 代谢自闭环 `ctrlPowered ↔ viable`） | `stone_passive_viable_not_autopoietic`, `flame_dissipative_no_branch_not_autopoietic`, `thermostat_holds_target_yet_decoupled`, `autopoietic_reflex_witness_strictly_separates_L0_L1_L2`, `autopoietic_control_requires_active_choice_and_self_coupling` |
| [`ProtoValenceGenesis/MultiChannelAndBudget.lean`](ProtoValenceGenesis/MultiChannelAndBudget.lean) | 双通道合取维续（水 vs. 能量不可互代）、内生生存偏序 `ChannelDominates`、反标量化（直接调用 `Becoming.Kernel.Enriched`）、审议代谢开销自噬与压缩原生价值甜区 | `conjunctive_viability_pullback_strictly_partial`, `conjunctive_viability_refutes_scalar_utility`, `conjunctive_viability_monotone_aggregator_collapse`, `full_deliberation_starves_own_reserve`, `compressed_proto_valence_metabolic_sweet_spot` |
| [`ProtoValenceGenesis/AnticipatoryPullback.lean`](ProtoValenceGenesis/AnticipatoryPullback.lean) | `τ ≥ 2` 延迟悬崖陷阱（无记忆 `L3` 必死）、`L4` 预期张力维持永恒 `Becoming.Viability.Kernel`、零先验权重下的维续拉回偏序（对接 `Becoming.Weightings`）、马尔可夫毯内部前兆分化（`agent_through_sensory`） | `memoryless_reflex_crashes_at_delayed_cliff`, `concrete_memoryless_reserve_policy_crashes`, `anticipatory_tension_rescues_delayed_cliff`, `viability_pullback_induces_strict_partial_order`, `persistent_l4_survivor_must_differentiate_precursor_internally` |
| [`ProtoValenceGenesis/ValenceAlienationDuality.lean`](ProtoValenceGenesis/ValenceAlienationDuality.lean) | 线索脱耦劫持环境 `hijackEnvStep`（同一 `L4` 策略在耦合世界永存、在线索脱耦世界崩溃）、代理对偶权衡、有限平静前缀不可证伪墙 `验 ⊭`（`Becoming.FinitePrefixFirewall`）、自创生动力学不可推规范关切墙 `独 ⊭`（`ParamIndep.cannot_entail`） | `proto_valence_same_policy_hijacked_under_cue_decoupling`, `delayed_cliff_proxy_duality_tradeoff`, `finite_calm_prefix_never_certifies_coupled_valence`, `autopoietic_persistence_not_entails_normative_care`, `autopoietic_identical_orbits_opposite_care` |
| [`ProtoValenceGenesis.lean`](ProtoValenceGenesis.lean) | 统一总束模块与存在性阶梯构造定理 `proto_valence_genesis_unified_staircase`（附 Gate 4 局限与经验可证伪判据） | `proto_valence_genesis_unified_staircase` |

## 2. 边界与经验可证伪条件 / Limitations & Empirical Falsifiers

1. **模世之界（`验 ⊭`）：** 任何有限平静观测前缀 `[0, T]` 均无法区分耦合维续轨道与尚未触发的线索脱耦劫持轨道（`finite_calm_prefix_never_certifies_coupled_valence`）。
2. **线索代理对偶（Proxy Duality）：** 忽略前兆线索会在耦合延迟悬崖处失守；无独立储备校准而盲从线索则在线索脱耦劫持下耗竭崩溃（`delayed_cliff_proxy_duality_tradeoff`）。
3. **律义之界（`独 ⊭`）：** 即使自创生动力学、`Becoming.Viability.Kernel` 与原生价值轨道完全一致，仍不能推出对无回馈外部存在者的规范性关切（`autopoietic_persistence_not_entails_normative_care`）。
4. **经验可证伪判据（Rule 2）：** 真实系统若在交叉稀缺下被单一标量加权无损替代、在共储耗散下承受无限全盘审议而无枯竭、或在无储备回馈时仅凭局部代理线索免于脱耦劫持，即构成对相应建模前提的反例。

## 3. 核验命令 / Verification Commands

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/proto-valence-genesis/check_proto_valence_genesis.py
PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/proto-valence-genesis/check_proto_valence_genesis.py --check-only
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest experiments/integrated-correction/general-framework/generative-basis/lean/proto-valence-genesis/test_proto_valence_genesis_tampers.py -v
python3 -B tools/research/board.py check
```
