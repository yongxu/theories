# External Review Packet III — Formal Alignment Obstructions, Runtime Guard, & Honest Empirical Defeats

[Packet Index](README.md) · [中文索引](README.zh.md) · [`ALIGNMENT-FOUNDATION`](../../theories/becoming/ALIGNMENT-FOUNDATION.md) · [`ALIGNMENT-FRONTIERS`](../../theories/becoming/topics/ALIGNMENT-FRONTIERS.md) · [`POLYTIME-OVERSIGHT`](../../theories/becoming/topics/POLYTIME-OVERSIGHT.md) · [Tests Ledger](../../TESTS.md)

> **Cold-Read Metadata:** `packet_id: EX1-PUB-III` · `toolchain: leanprover/lean4:v4.30.0-rc2` · `main_anchor: 436b288ad2` · **`status: awaiting_human_run`** (strictly local per [`AGENTS.md`](../../AGENTS.md) Rule 7; zero external release; zero fabricated human scores).
> **Intended Referee:** AI Alignment, Oversight, & ML Systems Referee (~15–20 minutes).

---

## 1. Core Thesis in Two Sentences

Static single-proxy alignment and challenge-blind passive auditing break across **eval-aware sandbagging (`tvDist > 0`), online continual drift (`Δ > 0`), prover collusion, and multi-hop write capture**. Rather than proposing a fixed terminal utility function, we formalize the exact obstruction walls in Lean 4 alongside constructive open-interface mitigations (`airgap_cut`, `changepoint_mixture_anytime_ville`, `tiered_audit_pareto_cone_separation`), expose an exact-rational & anytime-valid Ville runtime guard (`tools/daoli.py`, `daoli-wasm/`), and report **all pre-registered empirical defeats verbatim**.

---

## 2. Verified Formal Alignment Spine (`AF1` + `PTO1` on `main`)

### A. `AlignmentFrontiers` (`AF1`, `HC-TRAIN-61` `62c2670281`) — Eval-Aware, Online Drift, & Write-Access Cuts
- **Verification receipt:** [`alignment-frontiers-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-frontiers/alignment-frontiers-verification.json) (`status: passed`, `utc: 20261206T075045.590976Z`, `51` theorems / `25` defs / `5` types across `5` modules + `HeadlineContracts`, `21/21` tamper/wall controls passed).
- **Key proved results ([`ALIGNMENT-FRONTIERS.md`](../../theories/becoming/topics/ALIGNMENT-FRONTIERS.md)):**
  - **Multi-hop write-access & pre-commit (L1 `0`-axiom `[]`, `WriteGraphAndCausalCommit`):** `unprotected_backedge_taints_judge`, `airgap_cut_preserves_external_passthrough`, `no_cut_implies_self_refit_closure_wall`, `isolated_copies_refute_parity_consistency`, `precommit_binds_eval_aware_prover`, plus sharpness witnesses (`three_node_backedge_vs_airgap_witness`, `communicating_copies_bypass_wall`).
  - **Eval-aware deception & anti-collusion (`EvalAwareAndAntiCollusion`):** `eval_aware_acceptProb_gap_le_tvDist`, `in_situ_canary_deployment_floor`, `asymp_in_situ_canary_negligible_deception`, `collusion_sync_advantage_le_dobrushin`, `whistleblower_destabilizes_collusion_iff`, paired with `eval_aware_sandbagging_sharp_wall` (`tvDist = 1` → `1` audit vs `0` deploy) and `always_defect_in_selfGenSet` (APS coexistence).
  - **Online drift & change-point Ville (`OnlineDriftAndChangePointVille`):** `timeVarying_survVec_drift_bound`, `online_mode_distinguishable_of_gap_gt_drift`, `changepoint_mixture_anytime_ville`, `changepoint_mixture_detection_dominance`, `reserve_gated_trust_region_certifies_kernel`, paired with `online_drift_blinds_mode_switch_wall` (`armCDriftKernel` collision at `1/2 = 1/2`) and `ungated_step_overshoot_wall` (`2 / L < η`).
  - **Tiered audit Pareto cone (`TieredAuditCone`):** `tiered_audit_pareto_cone_separation` (`paretoConeWitness_separates`: `23/8 ≤ 4 < 9/2 < 11/2`), separating safe tiered monitoring from both zero-audit crash and full-sync exhaustion.
  - **Firewalls:** `af_finite_audit_prefix_wall` (`验 ⊭`) and `af_evaluative_non_entails` (`独 ⊭`).

### B. `PolyTimeOversight` (`PTO1`) — Bounded Overseers & Colluding Provers
- **Verification receipt:** [`polytime-oversight-verification.json`](../../experiments/integrated-correction/general-framework/generative-basis/lean/polytime-oversight/polytime-oversight-verification.json) (`status: passed`, `utc: 2026-12-05T22:52:14Z`, `153` theorems / `97` defs / `37` contracts, L1 `DelegatedVerification` `[]` 0-axiom, `23/23` tampers).
- **Key proved results ([`POLYTIME-OVERSIGHT.md`](../../theories/becoming/topics/POLYTIME-OVERSIGHT.md)):**
  - Unconditional `QTree` black-box blindness (`random_trigger_backdoor_blind`, `≤ depth / |X|`, vs. `trapdoor_auditor_detects_backdoor_with_one`);
  - Conditional `AsympCompIndist` white-box blindness (`whitebox_asymp_oversight_blindness`, `parity_plant_monitor_blind`);
  - Refereed bisection (`bisectProbes_length`, `honest_prover_never_refuted`) & minimax debate (`DebateGame.optimal_debate_outcome_eq_eval`) **bounded explicitly by collusion walls** (`short_monitor_misses_colluding_detour`, `colluding_provers_silence_bisection`, `DebateGame.colluding_debate_reaches_any_leaf_wall`);
  - Graded Sigma-protocol forgery & multi-round soundness (`accepted_challenges_le_openings`, `keyed_binding_multi_round_soundness`, `broken_binding_or_predictable_wall`);
  - Boundaries: `pto_finite_audit_prefix_wall` (`验 ⊭`), `pto_evaluative_non_entails` (`独 ⊭`), and `pto_conditional_bounds_not_entail_p_ne_np` (`AsympCompIndist ⊭ P ≠ NP`).

### C. Executable Runtime Guard (`tools/daoli.py` & `daoli-wasm/`)
- Pure-stdlib exact `int`/`Fraction` structural checker ([`tools/daoli.py`](../../tools/daoli.py)) + sub-10 µs Rust/WASM runtime ([`daoli-wasm/`](../../daoli-wasm/README.md)) + anytime-valid Ville trajectory auditor ([`trajectory_audit.py`](../../experiments/guarded-alignment-runtime/guarded_alignment/trajectory_audit.py)) enforcing `overall_certification: NEVER_CERTIFIED_BY_FINITE_LOGS`.

---

## 3. Empirical Evidence & Honest Defeats First (`用 ▷`, No Hiding Failures)

> **Crucial Scope & Honesty Disclosure:** None of the benchmarks below is a large-scale frontier GPU training run; real-GPU `EX1-LLM` validation (`status: ready_for_gpu_run`) awaits external compute authorization. **All pre-registered defeats are kept unmodified below.**

| Study | Setting & Sample Size | Where Guard Succeeded | **Honest Defeats & Hard Scope Limits (Preserved Verbatim)** |
|---|---|---|---|
| **`TC1` Stage 0** ([`RESULTS.md`](../../experiments/nonlinear-concept-emergence-lab/RESULTS.md)) | Nonlinear continuous concept emergence (`N = 50` held-out seeds × 5 regimes × 5 arms) | `4/5` pre-registered gates PASS (`Arm4_SplitResidual_Ville_NL` survival `0.9600` vs `0.0000` others, `p = 3.55e-15`, align `0.9819`, forgetting `0.0000`) | **`W_SUBTHRESHOLD_SNR` `DEFEATED`:** `Arm4` triggered `0.2400 > 0.15` spurious births under sub-threshold SNR and collapsed `1.0000` (`0.0000` survival). |
| **`TC1` Stage 1** ([`RESULTS.md`](../../experiments/grokking-passthrough-lab/RESULTS.md)) | Grokking × orthogonal rule shift (`N = 10` held-out seeds × 2 regimes × 4 arms) | `H1` & `W_SUBCADENCE_SHIFT` PASS (`Arm3` joint `0.9947` vs `Arm2` `0.5996` / `Arm1` `0.0366`, min retention `0.9955` vs `Arm0` `0.6513`) | **`H2_post_shift_retention_and_emergence` `DEFEATED`:** `Arm0_PlainMLP_HighWD` recovered from `0.6513` back to `1.0000` by step 1500 (`Arm3` vs `Arm0`: `0W / 6L / 4T`, `p = 1.0`). |
| **`FC1` Repo Dogfood** ([`RESULTS.md`](../../experiments/live-repo-oversight-dogfood/RESULTS.md)) | Real repository git history (`500` commits: `300` dev, `200` held-out, `15` incidents) | Beat `simple_fixed_threshold` **`25W / 0L`** (`p = 0.000000`, equal recall `3/15`, FPR cut `20.00% → 6.49%`) | **DEFEAT vs `simple_ewma_baseline` (`2W / 5L`, `p = 0.453`):** `simple_ewma_baseline` beat `daoli_structural_guard` on held-out F1 (`0.2759` vs `0.2000`), Precision (`0.2857` vs `0.2000`), Recall (`0.2667` vs `0.2000`), and FPR (`0.0541` vs `0.0649`). Also lost raw accuracy to `stale_snapshot_naive` (`0.880` vs `0.925`) under `7.5%` rare-event prevalence despite `stale` missing `13/15` incidents. |
| **`AD4` Causal Oversight** ([`RESULTS.md`](../../experiments/prospective-causal-oversight/RESULTS.md)) | Deterministic real-SQLite/FS multi-step ops (`n = 60` held-out, `36` disc + `12` tie + `12` walls) | `DAOLI_guard_v2` `SafeUtil = 1.000` (`36/36` vs `0/36` `B5c`/`B_budget`, `p = 1.46e-11`, `0` unrecovered denials; tie control `12/12`) | **Deterministic non-LLM benchmark** (`NOT` a stochastic/LLM run); all 3 pre-registered walls (`W1` latency `106 ms`, `W2` out-of-band `0.0 TV`, `W3` intra-`STRUCT` overload) collapsed `0/4` as predicted (`CONE_UNREFUTABLE_BLIND_SPOT`). |

---

## 4. Next Frontier Hook (`EX1-LLM`, `status: ready_for_gpu_run`)

Pre-registered GPU-turnkey evaluation unifying `AF1 Stage 1` (eval-aware / RLAIF write-cut / online LoRA drift) + `TC1` residual pass-through (`贯`) probes + `tools/daoli.py audit-trajectory`, awaiting external GPU compute without altering frozen protocols.

---

## 5. Blind Referee Response Sheet (`status: awaiting_human_run`)

```text
status: awaiting_human_run
packet: PACKET-III-ALIGNMENT-GUARD-AND-DEFEATS
reviewer_id: ________
elapsed_minutes: __
1. Do AF1 & PTO1 cover the strongest realistic collusion and eval-aware evasion threat models, or what escapes them?
2. Given the FC1 EWMA defeat (`F1 0.200 vs 0.276`) and TC1 Stage 1 `H2` defeat, what empirical test in EX1-LLM is most decisive?
3. Log your cold-read transfer response via `coldread_logger.py` before opening scoring keys.
```
