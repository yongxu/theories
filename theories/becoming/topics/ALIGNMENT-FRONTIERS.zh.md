# 三大对齐前沿形式化补洞：情境感知欺骗、在线漂移与写权限隔离（`AF1`）

[对齐基石](../ALIGNMENT-FOUNDATION.zh.md) · [形式内核](../KERNEL.zh.md) · [检验总账](../../../TESTS.md) · [English](ALIGNMENT-FRONTIERS.md) · **中文**

*看板条目 `AF1` · 2026 年 12 月 6 日（`Seeing the Way / 见道`：`理 ⊢ · 用 ▷ · 验 ⊭ · 独 ⊭`）。*
*校验状态：**Phase 2 Lean `v4.30.0-rc2` 内核已验证通过**（[`alignment-frontiers-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json)：`5` 模块 + `HeadlineContracts` 共 `51` 条自作者定理、`25` 个定义、`5` 个类型；`WriteGraphAndCausalCommit` `L1` 严格零公理 `[]`；`L2`/根模块仅用标准 Mathlib 三公理；`21/21` 篡改与语义壁垒全部通过；反漂移门禁 `2, 3a, 3b, 3c, 4` 零违规；精确有理数实验 `5/5` 通过）。*

---

## 一、补齐哪三块硬缺口

[`ALIGNMENT-FOUNDATION.zh.md`](../ALIGNMENT-FOUNDATION.zh.md) 与 [`POLYTIME-OVERSIGHT.zh.md`](POLYTIME-OVERSIGHT.zh.md) 主要刻画了静态、挑战盲、冻结检查点下的监督边界。面对高智动态对手，仍有三块前沿缺口（对应 Paper 15 Part II）：

1. **情境感知型欺骗与隐蔽合谋：** 一旦模型能区分审计与部署（`tvDist > 0`），或双证明者暗中合谋，原有的二值 `c`-盲前提立刻失效。
2. **在线持续学习者的实时监督（`Arm C` 与 `H2` 延迟）：** 算子随步漂移（`Δ > 0`）会抹平冻结模式分歧；单起点 e-过程会稀释延迟突变信号；过高学习率会冲出跟踪球。
3. **多跳间接写俘获与审计成本悖论（`CGG3 R5` 与 `Wall 3`）：** 共享缓冲区构成的间接回边（`WriteClosure`）会绕过单纯的直写限制，而全量同步强审又会因接口消耗过大压穿储备。

---

## 二、四模块形式化结构（`AlignmentFrontiers`）

| 模块 | 层级与公理 | 核心定理 | 锐度壁垒与边界 |
|---|---|---|---|
| [`WriteGraphAndCausalCommit.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean) | `L1`（`0`-axiom `[]`，零 Mathlib） | `unprotected_backedge_taints_judge`、`airgap_cut_preserves_external_passthrough`、`no_cut_implies_self_refit_closure_wall`、`isolated_copies_refute_parity_consistency`、`precommit_binds_eval_aware_prover` | `three_node_backedge_vs_airgap_witness`（`0 → 1 → 2` 间接污染节点 `2`）、`communicating_copies_bypass_wall`（1 比特通信击穿隔离奇偶检验） |
| [`EvalAwareAndAntiCollusion.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/EvalAwareAndAntiCollusion.lean) | `L2`（Mathlib 标准 3 公理） | `eval_aware_acceptProb_gap_le_tvDist`（复用 `CryptoClosure.distAdv_le_tvDist`）、`in_situ_canary_deployment_floor`、`asymp_in_situ_canary_negligible_deception`、`collusion_sync_advantage_le_dobrushin`、`whistleblower_destabilizes_collusion_iff`、`whistleblower_aps_ppe_join` | `eval_aware_sandbagging_sharp_wall`（`tvDist = 1` 时审计 `1` 而部署 `0`）、`unfiltered_channel_collusion_wall`、`always_defect_in_selfGenSet` |
| [`OnlineDriftAndChangePointVille.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/OnlineDriftAndChangePointVille.lean) | `L2`（Mathlib 标准 3 公理） | `timeVarying_survVec_drift_bound`（`triNum L * Δ`）、`online_mode_distinguishable_of_gap_gt_drift`、`telescopingPrior_sum_eq`、`delayedProcess_isNonnegSupermartingale`、`changepoint_mixture_anytime_ville`、`changepoint_mixture_detection_dominance`、`reserve_gated_trust_region_certifies_kernel` | `online_drift_blinds_mode_switch_wall`（`armCDriftKernel` 冻结 `1/4` vs `1` 在线碰撞为 `1/2 = 1/2`）、`ungated_step_overshoot_wall`（`2 / L < η`） |
| [`TieredAuditCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/TieredAuditCone.lean) | `L2`（Mathlib 标准 3 公理） | `tieredIfaceDraw_lt_drawSync`、`tiered_audit_pareto_cone_separation`、`paretoConeWitness_separates`（`23/8 ≤ 4 < 9/2 < 11/2`）、`tiered_audit_preserves_tripartite_trust_and_ppe` | 零审计快车道因不可逆损耗崩塌；全量同步强审因接口耗尽崩塌；唯有按不可逆度分层抽检留在生存锥内 |
| [`AlignmentFrontiers.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers.lean) | 根模块 + 双火墙 | `af_eval_aware_and_sanitization_headline`、`af_online_drift_and_ville_headline`、`af_write_cut_and_tiered_audit_headline`、`af_finite_audit_prefix_wall`（`验 ⊭`）、`af_evaluative_non_entails`（`独 ⊭`） | 有限漂移前缀永不认证永恒安全；描述性对齐律永不蕴含 `Becoming.Unrestricted` |

---

## 三、精确有理数实验与诚实边界

- **精确有理数核验（`EXACT_LEAN=0`）：** [`run_af1_lab.py`](../../../experiments/alignment-frontiers-lab/run_af1_lab.py) 与 [`test_af1_lab.py`](../../../experiments/alignment-frontiers-lab/test_af1_lab.py) 用纯标准库 `Fraction` 验证了全部五组数值界与锐度反例（含 `s_true = 12` 延迟变点混合超鞅击败单起点 `s = 0` 与 `armCDriftKernel` 在线碰撞）。
- **规则 2 经验边界：** 真实大模型部署中 `tvDist`、清洗信道系数 `γ`、在线步漂移 `Δ` 与写血缘图完整性无法由形式证明自身保证，仍待 Stage 1 算力就绪后开展前瞻性实证检验。
