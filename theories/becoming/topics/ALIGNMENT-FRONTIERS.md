# Three Alignment Frontiers: Eval-Aware Deception, Online Drift, & Write-Access Cuts (`AF1`)

[Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Formal Kernel](../KERNEL.md) · [Tests Ledger](../../../TESTS.md) · **English** · [中文](ALIGNMENT-FRONTIERS.zh.md)

*Row `AF1`, 6 December 2026 (`Seeing the Way` `见道`: `理 ⊢ · 用 ▷ · 验 ⊭ · 独 ⊭`).*
*Verification status: **Phase 2 Lean `v4.30.0-rc2` kernel-verified** ([`alignment-frontiers-verification.json`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json): `51` authored theorems, `25` defs, `5` types across `5` modules + `HeadlineContracts`; `WriteGraphAndCausalCommit` `L1` strictly `0`-axiom `[]`; `L2`/root standard Mathlib `{Classical.choice, Quot.sound, propext}`; `21/21` tamper/wall controls passed; Gates `2, 3a, 3b, 3c, 4` `0` findings; `5/5` exact-`Fraction` lab tests OK).*

---

## 1. What Gap This Closes

[`ALIGNMENT-FOUNDATION.md`](../ALIGNMENT-FOUNDATION.md) and [`PolyTimeOversight`](POLYTIME-OVERSIGHT.md) characterize static, challenge-blind, frozen-checkpoint oversight. Three real-world failure frontiers remained open ([Paper 15 Part II](../../../papers/compositional-alignment-formal-answer-and-five-walls/paper15-compositional-alignment-formal-answer-and-five-walls.md)):

1. **Situationally Aware Deception & Multi-Agent Collusion:** Once an agent distinguishes evaluation from deployment (`tvDist > 0`) or two provers coordinate via steganography, binary `c`-blindness fails.
2. **Online Continual Learners (`Arm C` & `H2` Lag):** Frozen-checkpoint survival distinctions collide when operators drift (`Δ > 0`), single-origin e-processes dilute delayed onsets, and high learning rates overshoot viability tubes.
3. **Multi-Hop Write Capture & Audit Overhead (`CGG3 R5` & `Wall 3`):** Indirect write backedges (`WriteClosure`) bypass naive scalar locks, while synchronous full auditing exhausts interface reserves.

---

## 2. Four-Module Formal Structure (`AlignmentFrontiers`)

| Module | Layer / Axioms | Key Theorems | Sharpness Walls & Limits |
|---|---|---|---|
| [`WriteGraphAndCausalCommit.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/WriteGraphAndCausalCommit.lean) | `L1` (`0`-axiom `[]`, zero Mathlib) | `unprotected_backedge_taints_judge`, `airgap_cut_preserves_external_passthrough`, `no_cut_implies_self_refit_closure_wall`, `isolated_copies_refute_parity_consistency`, `precommit_binds_eval_aware_prover` | `three_node_backedge_vs_airgap_witness` (`0 → 1 → 2` taints node `2`), `communicating_copies_bypass_wall` (1 shared bit beats parity isolation) |
| [`EvalAwareAndAntiCollusion.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/EvalAwareAndAntiCollusion.lean) | `L2` (Mathlib Std-3) | `eval_aware_acceptProb_gap_le_tvDist` (via `CryptoClosure.distAdv_le_tvDist`), `in_situ_canary_deployment_floor`, `asymp_in_situ_canary_negligible_deception`, `collusion_sync_advantage_le_dobrushin`, `whistleblower_destabilizes_collusion_iff`, `whistleblower_aps_ppe_join` | `eval_aware_sandbagging_sharp_wall` (`tvDist = 1` gives `1` audit vs `0` deploy), `unfiltered_channel_collusion_wall`, `always_defect_in_selfGenSet` |
| [`OnlineDriftAndChangePointVille.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/OnlineDriftAndChangePointVille.lean) | `L2` (Mathlib Std-3) | `timeVarying_survVec_drift_bound` (`triNum L * Δ`), `online_mode_distinguishable_of_gap_gt_drift`, `telescopingPrior_sum_eq`, `delayedProcess_isNonnegSupermartingale`, `changepoint_mixture_anytime_ville`, `changepoint_mixture_detection_dominance`, `reserve_gated_trust_region_certifies_kernel` | `online_drift_blinds_mode_switch_wall` (`armCDriftKernel`: `1/4` vs `1` frozen collides at `1/2 = 1/2` online), `ungated_step_overshoot_wall` (`2 / L < η`) |
| [`TieredAuditCone.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers/TieredAuditCone.lean) | `L2` (Mathlib Std-3) | `tieredIfaceDraw_lt_drawSync`, `tiered_audit_pareto_cone_separation`, `paretoConeWitness_separates` (`23/8 ≤ 4 < 9/2 < 11/2`), `tiered_audit_preserves_tripartite_trust_and_ppe` | Zero-audit fast lane crashes (`reserve < zeroAuditBurden`), full-sync exhausts interface (`reserve < fullSyncBurden`) |
| [`AlignmentFrontiers.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/AlignmentFrontiers.lean) | Root + Firewalls | `af_eval_aware_and_sanitization_headline`, `af_online_drift_and_ville_headline`, `af_write_cut_and_tiered_audit_headline`, `af_finite_audit_prefix_wall` (`验 ⊭`), `af_evaluative_non_entails` (`独 ⊭`) | Bounded finite prefixes never certify eternal drift safety; descriptive frontier laws never entail `Becoming.Unrestricted` |

---

## 3. Exact-`Fraction` Lab & Honest Boundaries

- **Lab (`EXACT_LEAN=0`):** [`run_af1_lab.py`](../../../experiments/alignment-frontiers-lab/run_af1_lab.py) and [`test_af1_lab.py`](../../../experiments/alignment-frontiers-lab/test_af1_lab.py) verify all five bounds in exact rational arithmetic (including the `s_true = 12` delayed-onset Ville mixture beating single-origin `s = 0` and exact `armCDriftKernel` collision).
- **Rule 2 Empirical Humility:** Measuring real `tvDist μ_dep μ_eval`, Dobrushin `γ`, step drift `Δ`, or transformer write-graph completeness on live LLM deployments requires empirical trials (Stage 1, deferred while compute is prepared).
