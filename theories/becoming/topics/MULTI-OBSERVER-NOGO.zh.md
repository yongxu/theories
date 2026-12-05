# 多内部观察者 No-Go：局域友好性、退相干—广播度相变桥与 Frauchiger–Renner（`CFP4`）

[首页](../../../README.md) · [English](MULTI-OBSERVER-NOGO.md) · [学术论文 (EN)](../../../papers/multi-observer-local-friendliness/paper-en.md) · [论文说明](../../../papers/multi-observer-local-friendliness/README.md) · [因果流物理](CAUSAL-FLOW-PHYSICS.md) · [空间与投影](CAUSAL-SPACES-AND-PROJECTIONS.md) · [必然规律](INEVITABLE-LAWS-AND-LOSS.md) · [形式内核](../KERNEL.md) · [测试账本](../../../TESTS.md)

*2026 年 12 月 4 日（工作行 `CFP4`，源记录：[Ren 2026-12-04 指令](../../../sources/15-codex-theory-conversations/2026-12-04-multi-observer-local-friendliness-and-frauchiger-renner.md)）。*

## 1. 这步突破了什么？

在单台测量仪器的情形下，[`CausalSpaceProjection.stage4_measurement_interpretation_firewall`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean)（`P5.10`）证明的是一个**纯逻辑欠决定性防火墙（`ParamIndep`）**：只要坍缩、多世界与隐变量被设定为给出相同的单观察者操作概率表，方程本身就无法区分它们。

`MultiObserverNoGo` 正面拆掉外部“海森堡切口”，把实验室内完成测量的朋友及其记忆寄存器放进同一条幺正因果流（见道）内部：

```mermaid
flowchart TD
    S1["单观察者防火墙 (CFP2 P5.10)<br/>ParamIndep 逻辑欠决定性"] -->|"把观察者也当作幺正子系统"| LF["局域友好性 (Bong et al. 2020)<br/>AOE + LocalAgency ⇒ |CHSH| ≤ 2<br/>严格弱于 Bell（3 设定 PR-box = 4）"]
    S1 -->|"4-qubit 记忆寄存器电路 (R, Fbar, S, F)"| FR["Frauchiger–Renner (2018)<br/>P(ok,ok) = 1/12 > 0 且 hRun ∧ (Q)∧(C)∧(S) → False<br/>非空视角模型仅放弃 (C)"]
    LF -->|"朋友记忆耦合热库 (CFP1)"| Bridge["退相干—广播度相变桥<br/>S₁F = √2(1 + Re c₀₁) · S₂F = (1+Re cA)(1+Re cB)/√2 − Im cA Im cB<br/>Englert (CFP3): D ≥ √(2√2 − 2) ⇒ |S₁F|, |S'₁F| ≤ 2"]
    FR -->|"超级观察者基矢扰动"| Bridge
    Bridge --> Quad["诠释代价四难困境<br/>3 个 LF 2-of-3 证人 + FR 视角证人"]
    Quad --> FW1["防火墙 1：单比特违背 ⇏ 宏观观察者保持 η > √2−1"]
    Quad --> FW2["防火墙 2：物理动力学 ⇏ 评价目标（生生）"]
```

## 2. 前提—定理—边界总账

| 模块 | 精确前提 | Lean 4 机检定理 | 诚实边界 |
|---|---|---|---|
| [`LocalFriendliness.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/LocalFriendliness.lean) | 有限概率表满足 `AOE`（开门读朋友时 `a = c`）+ `LocalAgency`（自由选择与局域性联合边际不变） | `oneFriend_implies_noSignaling`、`oneFriend_lf_chsh_le_two`、`twoFriend_lf_chsh_le_two`、`bellLocal_threeSetting_chsh_le_two`、`lf_strictly_weaker_than_bell`、`hasLocalAgency_without_aoe_can_signal` | `AOE + LocalAgency` 联合蕴含并严格强于可观测无信号（额外约束 `(b, c)`/`(a, c)` 联合边际）；但若放弃 `AOE`，仅靠 `LocalAgency` 仍允许 Alice 从 Bob 获得无信号破缺 |
| [`WignerDecoherencePhase.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/WignerDecoherencePhase.lean) | 3-qubit（`S₁, C, S₂`）与 4-qubit（`S₁, C, S₂, D`）受控幺正协议，接任意有限幺正环境 `(V, ω)` | `oneFriend_quantum_chsh_exact`、`oneFriend_quantum_chsh_alt_exact`、`oneFriend_quantum_refutes_lf`、`oneFriend_englert_closes_both_chsh`、`twoFriend_quantum_chsh_exact`、`twoFriend_one_sided_full_decoherence_kills_lf`、`biased_bath_separates_oneFriend_and_twoFriend`、`wigner_reversal_entropy_accounting_bridge` | 有限维希尔特空间；固定测量设定下的 CHSH 恢复；2-Friend 采用两侧独立环境；`M2.14` 并置两条独立初态协议（`\|+⟩⊗I/2 → CZ` 与 `bellPhiPlus → bellDisentangleU`） |
| [`FrauchigerRenner.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo/FrauchigerRenner.lean) | 显式 4-qubit 记忆寄存器幺正电路（`CNOT → Ctrl-H → CNOT`）+ 发生条件 `hRun` 与扁平化 `(Q), (C), (S)` | `fr_four_qubit_eq_hardy_embed`、`fr_ok_ok_prob_eq_one_twelfth`（`1/12 > 0`）、`fr_three_zero_transitions`、`frauchiger_renner_nogo`、`fr_perspectival_model_satisfies_Q_and_S`、`fr_superobserver_basis_disturbs_friend`、`fr_lab_proj_noncommutes_with_pointer` | 实为条件于发生事件 `hRun` 的扁平一阶重构（嵌套模态知识算子 $K_i K_j$ 不在该扁平编码内）；仅放弃 `(C)` 即可非空保留 `(Q)` 与 `(S)` |
| [`MultiObserverNoGo.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/MultiObserverNoGo.lean) | 综合 `MultiObserverSystem`、`CandidateFriendTable`、`ParamIndep` | `single_observer_underdetermination_vs_multi_observer_nogo`、`interpretation_cost_quadrilemma`（含全部 3 条 LF 2-of-3 证人与 FR 视角证人）、`perspectivalTableWitness_drops_only_aoe`、`multi_observer_firewall1_macroscopic_wall`、`multi_observer_firewall2_not_entails`、`multi_observer_cannot_entail_target` | 微观单比特违背不逻辑蕴含宏观无坍缩（防火墙 1）；物理动力学不蕴含 `生生`（防火墙 2） |

## 3. 四选一诠释代价矩阵

只要接受孤立超级观察者的量子干涉违背（`MatchesIsolatedQuantum`），就必须放弃下列前提之一（`interpretation_cost_quadrilemma`）：

| 诠释 / 物理路线 | 放弃哪一条 | 保留的机检性质 | 代价与检验方向 |
|---|---|---|---|
| **客观坍缩 / 宏观退相干** | `MatchesIsolatedQuantum`（`decoheredTableWitness` 在设定间复用 `x = 0` 退相干 `czFamily` 表） | `HasAOE ∧ HasLocalAgency ∧ ¬ MatchesIsolatedQuantum` | 预言宏观尺度下 $S_{\mathrm{1F}} > 2$ 违背会失效，由防火墙 1 留待实验判决（并不强制具体尺度上限） |
| **非局域 / 玻姆式隐变量** | `HasLocalAgency`（`(b, c)` 联合分布依赖 Alice 设定 `x`） | `HasAOE ∧ ¬ HasLocalAgency ∧ MatchesIsolatedQuantum`（`nonlocalTableWitness`） | 朋友记录的联合分布非局域地依赖远方设定 |
| **关系量子力学（RQM）/ 视角实在论 / 多世界** | `HasAOE` / 跨视角一致性 `(C)` | `¬ HasAOE ∧ HasLocalAgency ∧ MatchesIsolatedQuantum`（`perspectivalTableWitness`）+ `FRQuantumSoundness ∧ FRSingleOutcome ∧ ¬ FRConsistency`（`perspectivalCertain`） | 事实相对于因果接口成立；一旦路径可分辨度达到 $D \ge \sqrt{2\sqrt{2}-2}$（或相位相干降至 $\|\operatorname{Re} c_{01}\| \le \sqrt{2}-1$），固定设定 CHSH 违背即闭合 |
| **超决定论** | 测量自由选择 / 设定独立性 | 位于 `OneFriendModel` 与 `CandidateFriendTable` 之外 | 放弃测量设定与过去记录的统计独立 |

## 4. 跨会话协同（`CFP4` × `CFP5` × `CFP6`）

- **向下衔接 `CFP1`–`CFP3`：** 直接复用 `CausalFlowPhysics.pointerControlledUnitary`、`decoherenceFactor`、`cz_einselection_entropy_and_classicality`、`past_hypothesis_necessary_bell_countermodel`、`CausalSpaceProjection.hadamardU`、`stage4_measurement_interpretation_firewall` 与 `InevitableLaws.englert_wave_particle_inequality`，零重复定义、零 `UniversalKernel` 导入。
- **横向协同 `CFP5`（`QuantumUniqueness`，预留 `paper17`）：** `CFP5` 从信息因果律与局域正交性解释量子关联为何停在 $2\sqrt{2}$ 而非 PR-box 的 $4$；`CFP4` 直接借由 PR-box 证人（`lf_strictly_weaker_than_bell`）证明局域友好性严格弱于 Bell 定理，并用退相干相变刻画 $2 < S \le 2\sqrt{2}$ 的消退边界。
- **横向协同 `CFP6`（`QuantumOnticFoundations`，预留 `paper18`）：** `CFP4` 冻结后在[工作看板](../../../_process/BECOMING-WORKBOARD.md)与队列卡登记最终 commit SHA、模块/定理数与导出定理清单，为 `BEYOND-COPENHAGEN-FOUNDATIONS.zh.md` 供给多内部观察者局域友好性无go（LF + FR）支柱，与 `CFP5`、`CFP6` 并列交由 `HC1` 统一合流。

## 5. 本地复现校验（遵守 `AGENTS.md` 规则 7）

已验证包状态：`4` 个 Lean 模块（`105` 条定理、`59` 个定义、`9` 个类型）、`30` 条 `HeadlineContracts` 独立契约与 `21/21` 项篡改对照全部通过，仅使用标准 Lean 公理（`multi-observer-nogo-verification.json` SHA-256 前缀 `6d90eb8b25b1`）。

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/check_multi_observer_nogo.py
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/check_multi_observer_nogo.py --check-only
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/multi-observer-nogo/test_multi_observer_nogo_tampers.py
python3 -B -O papers/multi-observer-local-friendliness/verify_citations.py --strict-lines --gate
```
