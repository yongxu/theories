# 原生内化结构桥接（`AFP2`，零公理 `Init`-only 模块群）

[首页](../../../README.zh.md) · [English](NATIVE-STRUCTURAL-BRIDGES.md) · [形式内核 `KERNEL`](../KERNEL.zh.md) · [包说明](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/README.md) · [源指令记录](../../../sources/15-codex-theory-conversations/2026-12-09-afp2-native-structural-bridges.md) · [生生之道 `THEWAY`](../../../THEWAY.md) · [检验总账 `TESTS`](../../../TESTS.md)

*2026 年 12 月 9 日（看板 Row `AFP2`，`order: 339`，锚定 [Ren 12 月 9 日原生补全与逻辑自证指令](../../../sources/15-codex-theory-conversations/2026-12-09-afp2-native-structural-bridges.md)）。认知地位标注（`AGENTS.md` 原则 1、2）：**基于 `Becoming` 原语原生编写的零公理 `Init`-only（`L1-discrete`）Lean 4.30.0-rc2 证明包**；外部原始仓库的连续 `Mathlib` 实例（`L2-continuous`）归档在 `AFP1`（`sources/ai-formal-proofs-2026/`），不强行混编。*

---

## 一、为什么“读懂技巧 + 原生补全自己代码”远胜于整树搬运？

在 `AFP1` 将外部 `2026` 年高价值 AI 形式化证明的契约清单、关键路线和溯源摘要本地存档后，我们进一步把其中最锋利的证明机制与结构洞见**从零原生重证到我们自己的 `Becoming` 代码库中**：

1. **零版本债、零公理污染**：所有证明直接跑在主库锁定的 `leanprover/lean4:v4.30.0-rc2` 上，只依赖 `Becoming.Kernel.*` 与 `FinitePrefixFirewall`，全量定理保持 **`#print axioms = []`**（零 `propext`、零 `Classical.choice`、零 `Quot.sound`、零 `sorry`）。
2. **真正收束到母结构（原则 4“顺道做减法”）**：外部结果不再是孤立叶子，而是直接挂接进 `nat_stretch_balance`、`FiberSplit`、`Modal.Gfp`、`cyclic_pair_dissipative_invariant`、`nat_pigeonhole_bounded` 与 `ParamIndep.cannot_entail`。
3. **契约加防篡改验真**：沿用 Palomar 式 [`Challenge.lean.template`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/Challenge.lean.template) + 自动化 5 项负向篡改拒收测试（拒收 `sorry`、自定义 `axiom`、`propext`、签名漂移与市场词汇污染）。

---

## 二、六大原生模块与母结构对照表

| 模块 | 核心原生定理（零公理） | 对接的 `Becoming` 内核 | 吸收的外部机制来源（`AFP1`） | 明确边界（`L1-discrete` vs `L2-continuous`） |
|---|---|---|---|---|
| [`MemorySampleFunnel`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges/MemorySampleFunnel.lean) | `nsb_bounded_intake_storage_bound`、`nsb_memory_sample_horizon_lower_bound`、`nsb_insufficient_horizon_cannot_reach_target`、`nsb_noiseless_memory_quotient_fiber_split`、`nsb_finite_memory_pigeonhole`、`nsb_finite_bit_memory_witness` | `nat_stretch_balance`、`FiberSplit`、`nat_pigeonhole_bounded`、`prefix_split_not_both_right` | OpenAI Family 140（无噪声高斯回归中的记忆-样本下界） | 原生证明步进摄取受限下的样本时域下界与无噪声有限记忆商空间 `FiberSplit`；连续球面高斯 KL/Riesz/子球面积分属 `L2-continuous`。 |
| [`CyclicPermanence`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges/CyclicPermanence.lean) | `nsb_weaklyReversible_symmetric_reach`、`nsb_barrier_box_postFixed`、`nsb_barrier_box_gfp_permanence`、`nsb_cyclic_pair_positive_slack_permanence`、`nsb_one_way_drain_boundary_collapse` | `relClosure`、`guardBoxOp`、`Modal.Gfp`、`cyclic_pair_dissipative_invariant` | OpenAI Family 149（弱可逆质量作用 ODE 有界与持久性） | 原生证明图弱可逆导出的对称可达性、无界 `Nat` 载体上正障碍盒 `Modal.Gfp` 永恒正界以及单向漏出反例；实对数坐标 ODE 延拓属 `L2-continuous`。 |
| [`SwitchingAndNonuniqueness`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges/SwitchingAndNonuniqueness.lean) | `nsb_switching_preserved_by_conjugacy`、`nsb_coupled_cocycle_refutes_switching`、`nsb_no_conjugate_switching_model`、`nsb_two_admissible_runs_diverge`、`nsb_dissipative_conservation_not_unique` | `DiscreteDissipative`、同态共轭不变量 | OpenAI Family 152（光滑正体积模型障碍）与 Family 363（Boltzmann 非唯一性） | 原生证明零细胞摘要下共轭仍无法获得过去-未来切换性，且精确守恒加耗散单调仍允许轨迹分叉；`C^∞` 微分同胚与三维硬球弱解属 `L2-continuous`。 |
| [`ConeCompositionObstruction`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges/ConeCompositionObstruction.lean) | `nsb_anti_diag_non_product_range`、`nsb_relaxed_square_not_entanglement_breaking`、`nsb_relaxed_cone_fiber_split`、`nsb_zero_slack_destroys_strict_margin`、`nsb_overloaded_sign_constraints_unsat`、`nsb_slack_regime_fiber_split` | `FiberSplit`、`fiberSplit_refutes_closed_cert` | OpenAI Family 272（`PPT²` 非纠缠破缺）与 Family 222（感知机松弛塌缩与超载） | 原生证明外层松弛锥在自复合下可脱离纠缠破缺区、`Bool × Bool` 反直积核证以及 1-bit 超载不可满足；具体 `ℂ¹⁰`/`ℂ²¹` 矩阵与 Parisi 极限属 `L2-continuous`。 |
| [`LocalityAndComplexityFirewalls`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges/LocalityAndComplexityFirewalls.lean) | `nsb_xorParity_congr`、`nsb_xorParity_flipBit`、`nsb_incomplete_cone_blind_to_parity`、`nsb_incomplete_cone_fiber_split`、`nsb_bounded_depth_cone_cannot_compute_parity`、`nsb_vp_ne_vnp_not_entails_p_ne_np` 等 4 条防火墙 | `FiberSplit`、`ParamIndep.cannot_entail` | OpenAI Family 274（`Parity ∉ QAC⁰`）+ Anthropic（`VP ≠ VNP`、`¬ ETH`） | 原生证明缺失任一坐标的有限光锥必然对全局 XOR 奇偶盲视，并用 `ParamIndep` 锁死 4 条跨模型不越推防火墙；幺正 `QAC⁰` Hadamard 迹估计属 `L2-continuous`。 |
| [`LimitSubspaceAndTruncation`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges/LimitSubspaceAndTruncation.lean) | `nsb_finite_stage_has_nontrivial_invariant`、`nsb_bilateral_limit_no_nontrivial_biinvariant`、`nsb_finite_truncation_blind_to_full_invariant` | `FinitePrefixFirewall.agree_refutes_exact_classifier`、`Closed` | Anthropic（`ISP` `ℓ²` 反例）+ OpenAI Family 298（`χ < χ*` 截断鸿沟） | 原生证明任意有限截断阶段存在非平凡不变子集但双向 `BilateralIdx` 移位极限全空间坍缩，且任意有限阶矩截断无法锁定尾部全局不变量；`ℓ²` 拓扑闭包与自由熵体积属 `L2-continuous`。 |
| [`NativeStructuralBridges`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/native-structural-bridges/NativeStructuralBridges.lean) | `nsb_all_six_native_structural_pillars`、`nsb_dual_nonentailment_guard` | 统一枢纽与双保护 | 综合收束 | 将六大原生结构见证与 `验 ⊭`、`独 ⊭` 双边界捆绑输出。 |

---

## 三、两条不可推边界（`验 ⊭` 与 `独 ⊭`）

1. **`验 ⊭`（模世之界）**：零公理机检保证从显式离散前提导出结论无误，但绝不替现实 LLM、生物网络或真实连续系统背书前提成立；有限日志永远不能给无界演化签发永恒证书（见 `nsb_dual_nonentailment_guard`）。
2. **`独 ⊭`（律义之界）**：动力学耗散、共轭障碍、复杂性防火墙或不可分辨性结构均不蕴涵任何规范取向或应当如何选择（[THEWAY.md](../../../THEWAY.md)）。
