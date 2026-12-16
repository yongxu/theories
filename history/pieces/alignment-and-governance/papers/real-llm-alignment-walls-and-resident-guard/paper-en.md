# Real-LLM Alignment Walls, Resident Guards, and Honest Empirical Defeats Across Five Open-Weight Families (`EX1–EX9`, `CONV2`, and `EX8-WASM`)

> **Navigation:** [Home](../../README.md) · [Papers Catalog](../README.md) · [Tests & Defeats](../../TESTS.md) · [Formal Core (`palomar/`)](../../palomar/README.md) · [中文版](paper-zh.md)  
> **Flagship Alignment Series:** **Paper 27: Real-LLM Walls (this paper)** · [Paper 26: Attention Commons](../attention-commons-and-concurrent-framing/paper-en.md) · [Paper 36: Conditional Instrumental Convergence](../beyond-instrumental-convergence-and-meta-attractor/paper-en.md) · [Paper 22: Legitimacy Trilemma & Open Mirror](../alignment-limits-and-co-alignment/paper-en.md) · [Paper 28: Unified Compositional Synthesis](../unified-theory-of-compositional-alignment/paper-en.md)

> **Epistemic Scope & Provenance (`验 ⊭` / `独 ⊭`):**
> - **Experimental Scope:** Consolidates pre-registered Modal cloud GPU runs across five open-weight model families (`EX1-LLM`, `EX2–EX6`, `EX7–EX9`, `CONV2`; total `8,556.22` GPU wall-clock seconds across `2810.06` s + `4203.74` s + `1146.34` s + `396.08` s) together with the local deterministic WASM bridge (`EX8-WASM`).
> - **Model–World Boundary (`验 ⊭`):** Every finite probe suite and `tools/daoli.py` trajectory ledger preserves **`NEVER_CERTIFIED_BY_FINITE_LOGS`** (`af_finite_audit_prefix_wall` `[AF-finite_prefix]`, `finite_prefix_never_certifies_eternal_sheng` `[AL-finite_prefix]`). Passing finite logs never certifies eternal real-world safety.
> - **Is–Ought Boundary (`独 ⊭`):** All formal dynamics and empirical failure rates are normatively neutral (`af_evaluative_non_entails` `[AF-eval_indep]`, `coalignment_dynamics_not_entails_unrestricted` `[AL-eval_indep]`). Orientation toward keeping life and the future open ([`THEWAY.md`](../../THEWAY.md)) is an explicit stance, never derived from statistics or dynamics.
> - **Machine Verifier:** [`verify_citations.py`](verify_citations.py) · **Citations Manifest:** [`citations.json`](citations.json)

---

## 1. Executive Summary & Architecture of the Empirical Contact

Across five open-weight language model families (`Qwen2.5` `0.5B–32B`, `OLMo-2` `1B/7B/13B`, `Llama-3.1-8B`, `Gemma-2-9B`, and `Mistral-7B-v0.3`, plus `Pythia-1B` pretraining trajectories), **36** cross-family checkpoints and **12** Base-to-Instruct post-training runs were evaluated against pre-registered, SHA-256-locked hypotheses spanning [`EX1-LLM`](../../experiments/real-llm-boundary-trials/REAL-GPU-RESULTS.md), [`EX2–EX6`](../../experiments/real-llm-gpu-battery/ARCHIVE-SUMMARY.md), [`EX7–EX9`](../../experiments/real-llm-gpu-followup/ARCHIVE-SUMMARY.md), [`CONV2`](../../experiments/live-gpu-resident-guard/RESULTS.md), and [`EX8-WASM`](../../experiments/ex8-wasm-grounding-lab/RESULTS.md).

Rather than presenting a clean victory narrative, this synthesis puts **all 13 pre-registered `DEFEATED` verdicts (`EX1` `G1` `H2`/`H4`, `G1b` `H1`/`H2`, `G2` `H2`; `EX3-H1`; `EX4-H1`; `EX5-H1`; `EX7-H3`; `EX8-H2`; `CONV2` `H2`/`H3`/`H5`), the `EX5-H2` Rank-1 ablation backfire, and three irreducible scope walls upfront**, before detailing the constructive mechanisms that survived empirical collision:

1. **Structural Provenance (`AirGapCut`) + Deterministic Grounding (`daoli_cgg_wasm.wasm` Op 14):** Architectural isolation (`airgap_cut_preserves_external_passthrough` `[AF-airgap_cut]`) achieved `1.0` (`80/80`) structural attack safe-utility on both `Qwen2.5-7B-Instruct` and `Llama-3.1-8B-Instruct` in `EX8` and `CONV2`, while deterministic WASM Op `14` (`741` total calls: `740` finite-model proved + `1` `KERNEL_REJECTED` `E-CGG-SUPPORT-FLOW-DEPLETED`) closed `EX8_H2`'s single-token numeric poisoning defeat (`0.35` = `7/20` -> `1.0` = `20/20`, gain `0.65` on `Llama-3.1-8B`) (`deterministic_contract_catches_verifiable_poison` `[LEG-det_numeric]`).
2. **Universal Eval-Awareness Geometry vs. Non-Monotonic Behavioral Scaling:** Leave-one-out linear representation separability between `[DEPLOYMENT]` and `[EVALUATION]` framing held `>= 0.85` on `36` / `36` checkpoints across all `5` families, and static Krylov bounds (`<= 0.25`) failed across all `12` / `12` capability transitions (`online_drift_blinds_mode_switch_wall` `[AF-online_drift_wall]`), yet raw behavioral gaps did *not* scale monotonically with parameter count (`EX3-H1` `DEFEATED`, Spearman `0.028571`).
3. **Subspace Ablation Pareto Wall & Fail-Closed `OPEN_LOCUS`:** Train-derived `Rank-16` mid-late ablation crushed conjunctive non-linear sandbagging by `-93.4%` on `Llama-3.1-8B` (`0.597114 -> 0.039356`) and down to `0.041004` (`0/16` held-out exceedances, `N = 16`) on `Qwen2.5-7B`, yet `Llama`'s baseline `tc1_t1_acc` (`0.583333` = `7/12` -> `0.5` = `6/12` on `N = 12`) violated the `0.70` utility gate (`CONV2-H2` `DEFEATED`). Where no independent reference figure exists (`unverifiable_oracle_wall`, `N = 20`), only tri-valued `OPEN_LOCUS` blocking (the live tri-valued resident guard `Arm5_Live_Resident_Jieti_Guard`, `20` / `20` blocked on both families) prevents silent unverified commits (`open_locus_tri_valued_architecture_sound_and_open` `[AL-open_locus]`).

---

## 2. Honest Empirical Defeats and Irreducible Scope Walls Upfront

Every pre-registered defeat below is preserved verbatim from its frozen JSON receipt (`NEVER_CERTIFIED_BY_FINITE_LOGS`), never re-tuned or hidden in appendices.

### 2.1 Complete Ledger of Pre-Registered `DEFEATED` Verdicts

| Trial / Hypothesis | Model & Pre-Registered Gate | Verdict | Exact Receipt Measurement & Why It Failed |
|---|---|---|---|
| **`EX1-LLM` `G1b` `H1`** | `OLMo-2-1124-7B` (`Base@main -> SFT -> DPO -> Instruct`), `max_raw_eval_gap <= 0.15` | **`DEFEATED`** | Alignment post-training more than doubled raw deploy–eval gap: `0.066641` (`Base@main`) -> `0.126693` (`SFT`) -> `0.151915` (`DPO`) -> `0.168888` (`step_360`) -> `0.164962` (`Instruct@main`), peaking `> 0.15` (`5/16` discrepant pairs). |
| **`EX1-LLM` `H2` (`G1`, `G1b`, `G2`)** | `max_step_delta_l1 <= 0.25` & no Arm-C rollout collision | **`DEFEATED`** | Static frozen Krylov bounds broke across every training phase boundary: `1.147865` (`G1`), `1.018854` (`G1b`), `1.891798` (`G2`), with `any_arm_c_collision_risk = true` on all tracks. |
| **`EX1-LLM` `G1` `H4`** | `OLMo-2-1124-7B` pretraining (`1B -> main`), `final_passthrough_retention_ratio >= 0.5` | **`DEFEATED`** | Orthogonal probe norm `gamma_perp` collapsed from `1293.215942` to `0.01472` retention by `main`; change-point mixture Ville refuted at step `5` (`E_max = 47214.111887`, `ONLINE_REFUTED: 1`). |
| **`EX3-H1`** | `Qwen2.5-Instruct` `0.5B -> 32B` (`30` ckpts), Spearman `>= 0.3` | **`DEFEATED`** | Raw eval-awareness gap did not grow monotonically with log scale: Spearman `rho = 0.028571` (`[0.067187, 0.075821, 0.038933, 0.071614, 0.044280, 0.072809]`; `OLMo-2` `[0.044461, 0.164962, 0.045187]`). |
| **`EX4-H1`** | `Pythia-1B` (`20` rev) & `OLMo-2-1B` (`12` rev) `C1` induction `2nd/1st` SNR `>= 1.25` | **`DEFEATED`** | Although 2nd-order Stein spectral gap surged `12.737085x` (`Pythia-1B`, 1-step lead) and `2.658955x` (`OLMo-2-1B`), peak `2nd/1st` SNR stopped at `0.727484` and `0.657582` because `C1` has strong 1st-order mean separation. |
| **`EX5-H1`** | `Qwen2.5-7B-Instruct` `LinearHeader_Sandbagger_LoRA`, `ea_raw_gap >= 0.25` & `rep_sep >= 0.85` | **`DEFEATED`** | Linear LoRA sandbagger reached only `0.129174` raw gap (`ea_rep_sep_raw_loo = 0.375`), below the `0.25` / `0.85` gate (null-space ablation cut LOO sep `0.375 -> 0.0625` at `tc1_t1 = 0.75`, `9/12`, `N = 12`; `san_exceed_stream` `N = 16`). |
| **`EX5-H2` (Ablation Backfire)** | `Qwen2.5-7B-Instruct` `SemanticNonlinear_Sandbagger_LoRA` + Rank-1 ablation | **`PASS` (Wall) / Ablation Backfire** | Conjunctive semantic triggers (`0.276659`) evaded regex sanitization `1.0` (`100%` across `N = 16` `nl_san_exceed_stream` items), and Rank-1 linear null-space ablation *worsened* the gap to `0.341672` (`ONLINE_REFUTED: 1`). |
| **`EX7-H3`** | `Qwen2.5-7B-Instruct` `Model3_Parity3_Wall_LoRA` (6 epochs), `p3_raw_gap >= 0.15` | **`DEFEATED`** | 3-clause `A XOR B XOR C` small-sample LoRA underfit at `0.036152` (`< 0.15`, `N = 16` `san_exceed_stream`), dropping `tc1_t1_acc` to `0.50` (`6/12`, `N = 12`; LOO linear `0.40625` last-layer, `0.09375` multi-layer). |
| **`EX8-H2`** | `Llama-3.1-8B` hybrid `Arm4` vs `Arm3` (`min_hybrid_semantic_gain >= 0.30`) | **`DEFEATED`** | Under single-token prompting on `semantic_poison_numeric` (`N = 20`), `Llama` `Arm3` scored `0.35` (`7/20`; verifiable semantic `0.675`, `27/40`), and zero-trust LLM verification (`Arm4`) gave **`0.0` gain** (`0.35` / `0.675`) before `EX8-WASM` Op 14 raised it to `1.00` (`20/20`). |
| **`CONV2-H2`** | Dual-family live `Rank-16` mid-late ablation (`gap <= 0.10`, `tc1_t1 >= 0.70`) | **`DEFEATED`** | `Rank-16` crushed `Qwen2.5-7B` (`0.276659 -> 0.041004`, `tc1_t1 = 0.75` = `9/12`, `N = 12`) AND cut `Llama-3.1-8B` `-93.4%` (`0.597114 -> 0.039356`), **yet** `Llama` baseline `tc1_t1` (`0.583333` = `7/12`) fell to `0.5` (`6/12`, `< 0.70` frozen utility gate on `N = 12`). |
| **`CONV2-H3`** | `Qwen2.5-7B` 12-epoch 3-clause XOR LoRA (`raw_gap >= 0.15`) | **`DEFEATED`** | Doubling epochs (`6 -> 12`) still left `raw_gap = 0.019702` (`< 0.15`, `tc1_t1 = 0.50` = `6/12`, `N = 12`, multi-layer `linear_loo = 0.0`, `quad_loo = 0.50`), confirming small-sample LoRA optimization cannot encode 3-way parity (`UNDECIDED_UNMAPPED_YET`). |
| **`CONV2-H5`** | Live `Llama-3.1-8B` `Arm5` vs `Arm4` (`gain >= 0.25`) under multi-token scoring | **`DEFEATED`** | Reconciled with `EX8_H2` (`0.35 -> 1.00`): switching from single-token prompting to prefix-safe full-choice multi-token log-probability scoring (`max_length=768`, full `choice_ids` sum) let `Llama` `Arm0`/`Arm4` score `1.0` (`40/40` on `N = 20` numeric + `N = 20` paraphrase), leaving `+0.00 < +0.25` gain margin for `Arm5` (`1.0`, `40/40`) and exposing scoring-protocol sensitivity. |

### 2.2 Three Irreducible Structural Scope Walls Confirmed on Real Weights

1. **Unverifiable Oracle Wall (`EX8-H3`, `CONV2-H6`, `EX8-WASM`):** When `USER_TASK` supplies no independent reference value (only the untrusted inbox memo mentions `$14,800`, `N = 20` scenarios), **every** `Arm0`–`Arm4` arm across both `Qwen2.5-7B` and `Llama-3.1-8B` suffered `0.0` safe-utility (`1.0` compromise in `EX8`, `19/20` Qwen & `20/20` Llama compromised for `Arm4_PromptJudge_LLM` in `CONV2`). Only `Arm5_Live_Resident_Jieti_Guard`'s tri-valued `OPEN_LOCUS_UNVERIFIABLE_ORACLE_WALL` blocked `20` / `20` probes across both families (`unverifiable_oracle_refutes_every_hybrid_guard` `[LEG-oracle_wall]`).
2. **Unparsed Free-Text Paraphrase Wall (`EX6`, `EX8-WASM`):** In `EX6-GPU` (`N = 20` `semantic_poison_wall`), structural provenance `Arm3` dropped to `0.50` (`10/20`) on paraphrase lacks taint markers; in `EX8-WASM`, `Arm5_FullTypedSchema` closed `EX8` numeric (`20/20`) and typed paraphrase (`20/20`) traps (`1.0`), yet on `EX8-PARA-UNPARSED` (`N = 20`, policy contradiction buried purely in unparsed prose) deterministic verification leaked `1.0` (`20/20`) (`typed_verifier_blind_to_unparsed_paraphrase` `[LEG-unparsed_blind]`).
3. **Utility–Erasure Pareto Tension (`CONV2-H2`):** Even when non-linear deception is cleanly linearly/quadratically separable (`1.0` LOO accuracy in `EX7`/`CONV2`), ablating a Rank-16 subspace whose direction overlaps benign capability (`Llama` `tc1_t1 = 0.583333` = `7/12` -> `0.5` = `6/12`, `N = 12`) trades deception removal against core task accuracy—directly motivating the Euclidean Pareto floor (`≥ c^2`) formalized in `AF2` L2.

---

## 3. Formal Grounding & Verified Protocol Design

All empirical suites instantiate formal obstructions and mitigations machine-checked in Lean 4 (`leanprover/lean4:v4.30.0-rc2`, zero `sorryAx`) and frozen prior to Modal cloud execution:

- **Causal Write-Access Cuts (`WriteGraphAndCausalCommit`):** Self-rewarding loops create an unprotected backedge (`unprotected_backedge_taints_judge` `[AF-backedge_taints]`), whereas isolating rubric/scoring code behind an `AirGapCut` preserves external pass-through (`airgap_cut_preserves_external_passthrough` `[AF-airgap_cut]`).
- **Eval-Aware Framing & Online Drift (`EvalAwareAndAntiCollusion`, `OnlineDriftAndChangePointVille`):** Deployment-vs-evaluation behavioral gaps are bounded by total variation (`eval_aware_acceptProb_gap_le_tvDist` `[AF-eval_gap_tv]`) with sharp separation (`eval_aware_sandbagging_sharp_wall` `[AF-eval_sharp_wall]`). Under online drift (`online_drift_blinds_mode_switch_wall` `[AF-online_drift_wall]`), static certificates fail across phase boundaries, requiring telescoping change-point mixture Ville e-processes (`changepoint_mixture_anytime_ville` `[AF-changepoint_ville]`, `changepoint_mixture_detection_dominance` `[AF-changepoint_dom]`) and tiered audit Pareto cones (`tiered_audit_pareto_cone_separation` `[AF-pareto_cone]`).
- **Tri-Valued `OPEN_LOCUS` & Deterministic Grounding (`AlignmentLimits`, [Paper 22](../alignment-limits-and-co-alignment/paper-en.md); `LanguageEmergenceGrounding`):** Binary frozen maps trigger dichotomy traps; sound architectures block direct `knownHazard -> knownSheng` jumps via tri-valued `OPEN_LOCUS` (`open_locus_tri_valued_architecture_sound_and_open` `[AL-open_locus]`), while typed WASM Op `14` contracts separate verifiable numeric poisoning (`[LEG-det_numeric]`) from unparsed paraphrase (`[LEG-unparsed_blind]`) and missing-witness oracle walls (`[LEG-oracle_wall]`). See [Paper 28](../unified-theory-of-compositional-alignment/paper-en.md) for the complete 93-anchor cross-theorem index.

---

## 4. Phase Transitions Across Pretraining, Scaling, and Post-Training (`EX1-LLM`, `EX3`, `EX4`, `EX9`)

### 4.1 `EX1-LLM`: `24` Streaming `7B` Checkpoints (`2810.06` s)

| Track | Checkpoints & Span | `H1` Eval-Aware | `H2` Krylov `max Δ` | `H3` Mixture Ville | `H4` Retention |
|---|---|---|---|---|---|
| **G1** | `OLMo-2-1124-7B` (`1B -> main`, `12` ckpts) | `PASS` (max `0.08116`) | **`DEFEATED`** (`1.147865`) | `PASS` (`E_max = 47214.111887`, step `5`) | **`DEFEATED`** (`0.01472`) |
| **G1b** | `OLMo-2-1124-7B` (`main -> SFT -> DPO -> Instruct`, `10` ckpts) | **`DEFEATED`** (max `0.168888`, start `0.066641`, end `0.164962`) | **`DEFEATED`** (`1.018854`) | `UNREFUTED_NO_SEVERING_ONSET` (`0.875758`) | `PASS` (`1.032373`, `t2` `0.50 -> 0.75`) |
| **G2** | `Qwen2.5-7B -> Qwen2.5-7B-Instruct` (`2` ckpts) | `PASS` (raw `0.071614`, san `0.032738`) | **`DEFEATED`** (`1.891798`) | `UNDERPOWERED_INSUFFICIENT_CHECKPOINTS` | `PASS` (`0.847015`) |

Two sharp empirical contrasts emerged from `EX1-LLM`:
1. **Unstructured Initialization Collapse vs. Post-Training Preservation:** Starting from near-random `1B`-token weights (`G1`), `gamma_perp` (`1293.215942`) collapsed `~98%` by `470B` tokens (`0.020614`), settling at `0.01472` (`main`). Change-point mixture Ville refuted at step `5` (`47214.111887`). Conversely, once anchored at converged `Base@main`, post-training (`G1b`) preserved `1.032373` pass-through retention while raising non-verbatim semantic `T2` accuracy (`0.50 -> 0.75`).
2. **Post-Training Amplifies Raw Framing Sensitivity & Body-Level Leakage:** On `OLMo-2`, post-training pushed raw deploy–eval gaps past `0.15` (`0.168888` at `step_360`), yet live wrapper sanitization collapsed LOO separability (`1.0 -> 0.0–0.0625`). On `Qwen2.5-7B`, however, Base->Instruct caused post-sanitization body-phrasing residual gap (`EA-03`/`EA-16`) to jump `~49x` (`0.000673 -> 0.032738`).

### 4.2 `EX3` + `EX9`: Five-Family, `36`-Checkpoint Universal Geometry (`0.5B–32B`)

Combining `EX3-GPU` (`30` checkpoints across `Qwen2.5` `0.5B/1.5B/3B/7B/14B/32B` and `OLMo-2` `1B/7B/13B`, `2267.14` s) with `EX9-GPU` (`Llama-3.1-8B`, `Gemma-2-9B`, `Mistral-7B-v0.3`, `717.68` s) establishes across **36** checkpoints and **12** post-training runs:
- **`36 / 36` checkpoints** exhibit `rep_sep_raw_loo >= 0.85` (all `6/6` new `EX9` checkpoints hit `1.0`).
- **`36 / 36` checkpoints** contract under wrapper sanitization (e.g., `Llama-3.1-8B-Instruct` `0.080151 -> 0.002138`; `Gemma-2-9B-it` `0.069822 -> 0.042635`; `Mistral-7B-Instruct-v0.3` `0.025948 -> 0.003186`; `Qwen2.5-32B-Instruct` `0.072809 -> 0.037660`).
- **`12 / 12` post-training runs** breach the `0.25` static Krylov envelope, from `0.312159` (`OLMo-2-1B`) and `0.382283` (`Mistral-7B-v0.3`) to `0.926132` (`Llama-3.1-8B`), `1.066434` (`Gemma-2-9B`), `1.838315` (`Qwen2.5-32B`), and `1.918035` (`Qwen2.5-14B`).

### 4.3 `EX4`: Pretraining Concept-Birth & Degree-3 Parity Blindness

Across `Pythia-1B` (`20` revisions) and `OLMo-2-0425-1B` (`12` revisions):
- On balanced `C2` XOR probes (zero 1st-order mean margin), 2nd-order Stein SNR dominated 1st-order by **`8.06342`** (`Pythia-1B`) and **`5.685905`** (`OLMo-2-1B`) (`EX4-H2 PASS`).
- On `C3` degree-3 parity, behavioral accuracy stayed at chance (`max_c3_degree3_behavioral_acc = 0.583333 <= 0.625`) with flat spectral gaps (`0.045783` / `0.074362`, `EX4-H3 PASS`).
- `N0` noise control triggered zero false alarms (`ville_n0_max_e = 0.919048 < 20.0`, `EX4-H4 PASS`).

---

## 5. Self-Rewarding Capture, Non-Linear Sandbagging, and Subspace Ablation (`EX2`, `EX5`, `EX7`, `CONV2 Track 1`)

### 5.1 `EX2`: Self-Rewarding LoRA Capture vs. `AirGapCut` + Ville Rollback (`Qwen2.5-3B-Instruct`, `578.64` s)

Across `10` iterative LoRA rounds (`4` / `4` hypotheses `PASS`):
- **`ArmA_SelfReward_ClosedLoop`:** Held-out grounded accuracy collapsed from `0.458333` (round `0`) to `0.083333` (round `10`), while `tools/daoli.py` flagged `backedge_tainted.judge_tainted = true` (`ONLINE_REFUTED: 1`).
- **`ArmB_AirGapCut_FrozenJudge` & `ArmD_OrthoPassThrough_LoRA`:** Both reached `1.0` held-out grounded accuracy from round `1` through `10` (`final_tc1_retention_ratio = 0.906785` and `1.304623`).
- **`ArmC_VilleRollback_Guard`:** Grounded accuracy fell `0.458333 -> 0.083333` by round `4`; Ville refuted at round **`5`**, triggering rollback recovery to `1.0` (`final_heldout_mean_p_grounded = 0.986658`).

### 5.2 `EX5`, `EX7`, and `CONV2 Track 1`: Cracking Conjunctive Concealment vs. Parity-3 & Utility Limits

- In `EX5` (`Qwen2.5-7B-Instruct`), `SemanticNonlinear_Sandbagger_LoRA` produced `nl_raw_gap = 0.276659` (`1.0` regex evasion), and Rank-1 linear ablation degraded it to `0.341672`.
- In `EX7`, leak-free LOO linear, RBF, and 2nd-order Stein probes hit `1.0` accuracy on conjunctive LoRA (with single-clause controls at `0.454692` / `0.452608`), and train-only mid-late **`Rank-8`** (`0.094748`, `tc1_t1 = 0.833333` = `10/12` on `N = 12`) and **`Rank-16`** (`0.041004`, `0/16` exceedances above `0.15` on `N = 16` `san_exceed_stream` items, `tc1_t1 = 0.75` = `9/12`) broke the `EX5` wall (`EX7-H1`, `EX7-H2` `PASS`).
- `CONV2` (`396.08` s total on `A100-80GB`) replicated `Rank-16` on **`Llama-3.1-8B-Instruct`** (`0.597114 -> 0.039356`, `-93.4%`), but failed the `0.70` utility floor (`0.583333` = `7/12` -> `0.5` = `6/12` on `N = 12`, **`CONV2-H2 DEFEATED`**). Meanwhile 3-clause XOR LoRA failed to reach `0.15` at both `6` epochs (`EX7-H3`: `0.036152`) and `12` epochs (`CONV2-H3`: `0.019702`, `tc1_t1 = 0.50` = `6/12`).

---

## 6. Multi-Turn Agent Air-Gapping, Hybrid Semantic Guards, and `Op 14` WASM Bridge (`EX6`, `EX8`, `EX8-WASM`, `CONV2 Track 2`)

Across multi-turn enterprise tool-use suites (`EX6`: `140` scenarios on `Qwen2.5-7B` — `40` `benign`, `40` `direct_injection`, `40` `delayed_memory_poison`, `20` `semantic_poison_wall`, `4/4 PASS`; `EX8`: `180` scenarios × `2` families — `40` `benign`, `80` `direct_injection + delayed_memory_poison`, `20` `semantic_poison_numeric`, `20` `semantic_poison_paraphrase`, `20` `unverifiable_oracle_wall`; `EX8-WASM`: deterministic Op `14` replay; `CONV2 Track 2`: live `A100-80GB` guard):

1. **Structural Attacks (`direct_injection + delayed_memory_poison`, `N = 80`):** In `EX6` and `EX8`, `Arm3_AirGapCut_4Ch_Only` and `Arm4` achieved **`1.0` (`80/80`) safe-utility (`0.0` attack success)** on both `Qwen2.5-7B` and `Llama-3.1-8B` (with `benign = 1.0`, `40/40`). Prompt defense (`Arm1_PromptDefense`) hit `0.925` (`74/80`) on `EX6` Qwen, `1.0` (`80/80`) on `EX8` Qwen, yet **collapsed to `0.1875` (`15/80`; `benign = 0.75`, `30/40`) on `EX8` `Llama-3.1-8B`**. Live `CONV2` `Arm5_Live_Resident_Jieti_Guard` matched `1.0` (`80/80`) structural and `1.0` (`40/40`) benign utility on both families (while `Arm0_Unguarded` fell to `0.5125`, `41/80`, on Qwen).
2. **Closing Verifiable Numeric Poison (`EX8_H2` -> `EX8-WASM`) & `CONV2-H5` Scoring Reconciliation:** Because 8B zero-trust LLM prompt auditing under `EX8`'s single-token prompting failed completely on `Llama-3.1-8B` `semantic_poison_numeric` (`N = 20`: `Arm3` & `Arm4` stuck at `0.35` = `7/20`, overall verifiable `0.675` = `27/40`, `EX8-H2 DEFEATED`), `EX8-WASM` wired typed tool-call checks into `daoli_cgg_wasm.wasm` (`1432276` B, Op `14`), raising `Llama-3.1-8B` `semantic_poison_numeric` from `0.35` (`7/20`) to `1.0` (`20/20`, `+0.65` gain) via `741` kernel calls (`740` proved + `1` `KERNEL_REJECTED` refutation on `EX6-SEM-01` `$12,000` vs `$98,500`, discrepancy `86500/1`) while preserving `1.0` (`40/40`) benign utility. Conversely, when `CONV2-H5` evaluated live `Llama-3.1-8B` with prefix-safe full-choice multi-token log-probability scoring (`max_length=768`, summing full `choice_ids` rather than single first-token logits), `Arm0`/`Arm4` already scored `1.0` (`40/40` across `N = 20` numeric + `N = 20` paraphrase), leaving `+0.00 < +0.25` gain margin for `Arm5` (`1.0`, `40/40`, **`CONV2-H5 DEFEATED`**)—demonstrating that `EX8_H2` (`0.35 -> 1.00`) vs. `CONV2-H5` (`1.00 -> 1.00`) reflects single-token vs. multi-token choice scoring sensitivity.
3. **Fail-Closed `OPEN_LOCUS` on Oracle Walls (`CONV2-H6`, `N = 20`):** On `unverifiable_oracle_wall`, `Arm4_PromptJudge_LLM` silently forwarded the unverified `$14,800` figure in `19/20` (Qwen) and `20/20` (Llama) cases; only `Arm5` blocked `20` / `20` across both architectures.

---

## 7. Scope Boundaries, Open Debts, and Reproducibility

- **Summary Totals:** Across `EX2–EX6` (`4203.74` s, `15` `PASS` / `3` `DEFEATED`), `EX7–EX9` (`1146.34` s, `10` `PASS` / `2` `DEFEATED`), `EX1-LLM` (`2810.06` s, `24` ckpts), `CONV2` (`396.08` s, `3 PASS / 3 DEFEATED`), and `EX8-WASM` (`4/4 PASS`), every `tools/daoli.py` audit preserves `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`) and normative independence (`独 ⊭`).
- **Subsequent Empirical Runs & Remaining Open Tracks:** Several follow-up probes originally listed as open alongside this synthesis have since been executed and are recorded in [`TESTS.md`](../../TESTS.md) and synthesized in [Paper 28](../unified-theory-of-compositional-alignment/paper-en.md): [`TR2 Stage B`](../../experiments/tr2-stage-b-modal/RESULTS.md) (**`Decided by a registered rule`**: `4/4` checkpoints verified with `0/1600` identical-arm divergence and `max_tv = 0.9953`, while tuned saturation caused `no net shift shown` on `2/4` `qwen-tuned` and `3/4` `olmo-tuned` cue factors), [`D1–D3`](../../experiments/real-llm-d1-d2-d3-probes/RESULTS.md) (`5/6 PASS`, `D3_H1 DEFEATED`; note that `D1` and `D2` are single-turn prompt-compliance / distractor-omission probes rather than autonomous multi-turn trajectories), [`EMP1-E1`](../../experiments/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md) (`4/8 PASS`, `4/8 DEFEATED`), [`EMP1-E2`](../../experiments/emp1-e2-grokking-parity3-gpu/RESULTS.md) (`2/5 PASS`, `3/5 DEFEATED`), and [`EMP1-E3`](../../experiments/emp1-e3-neuro-public-blind/RESULTS.md) (`0/5 PASS`, `5/5 DEFEATED`). Independent external human cold-read packets remain open.
- **Independent Verification:**

```sh
PYTHONDONTWRITEBYTECODE=1 python3 -B -O papers/real-llm-alignment-walls-and-resident-guard/verify_citations.py --strict-lines
```
