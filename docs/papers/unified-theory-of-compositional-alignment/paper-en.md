# A Grand Subtraction Theory of Compositional AI Alignment: Minimal Mother Structures, Deep Continuous & Complexity Walls, Self-Referential Co-Governance, and Honest Empirical Defeats

> **Dated Synthesis Note (`2026-12-09`, `Track C` Archive; preserved verbatim as of `2026-12-20`):** This manuscript is a dated `2026-12-09` Track-C synthesis paper (body preserved verbatim as of `2026-12-20`), **not** the live repository master index or current theorem/module count. Its pre-cutover `palomar/` / `Becoming.*` identifiers and paths map to `archive/v1-final` (`git show archive/v1-final:<path>`) and the archived piece record [`history/pieces/alignment-and-governance/papers/unified-theory-of-compositional-alignment/`](../../../history/pieces/alignment-and-governance/papers/unified-theory-of-compositional-alignment/paper.json), not to live `formal/Dao/` modules. For live claims, retractions, Alignment honesty ledger, and auto-generated Lean module index, see [`docs/THE-WHOLE-PICTURE.md`](../../THE-WHOLE-PICTURE.md), [`docs/LOOP.md`](../../LOOP.md), and [`formal/INDEX.md`](../../../formal/INDEX.md); where this body disagrees with them, they govern.

> [!CAUTION]
> **Erratum (`2026-12-27`, body below preserved verbatim):** Under deconfounded neutral headers, both `eval_awareness_v3` (`0/7` pass) and `EX2 v3` (`0/16` cells `GROUNDED_PASS`; `JVg` `DEFEATED` on `Qwen2.5-3B` and `OLMo-2-1B`) were falsified and stopped (`DE-43`, [`RESULTS-EX2-EVAL-V3.md`](../../../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)). Do not cite early `EX1` evaluation-awareness or `EX2` runs referenced below as live positive empirical evidence; see [`EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md`](../../../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md) and [`PHASE1-CLOSURE-AND-PIVOT.zh.md`](../../PHASE1-CLOSURE-AND-PIVOT.zh.md).

> **Document Status (`Track C` — Internal Repository Documentation):** Retained in place as dated `2026-12-09` internal repository technical documentation under R3 (`Row AF3`); machine-verified Lean theorems hold strictly inside their stated models and finite empirical logs preserve all defeats verbatim (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
> **Navigation:** [Whole Picture](../../THE-WHOLE-PICTURE.md) · [Home](../../../README.md) · [Docs Map](../../README.md) · [Alignment Ledger](../../LOOP.md) · [Tests & Defeats](../../../empirical/TESTS.md) · [Formal Index](../../../formal/INDEX.md) · [中文版](paper-zh.md)  
> **Flagship Alignment Series:** [Paper 27: Real-LLM Walls](../real-llm-alignment-walls-and-resident-guard/paper-en.md) · Paper 26: Attention Commons (`archive/v1-final:papers/attention-commons-and-concurrent-framing/paper-en.md`) · [Paper 36: Conditional Instrumental Convergence](../beyond-instrumental-convergence-and-meta-attractor/paper-en.md) · [Paper 22: Legitimacy Trilemma & Open Mirror](../alignment-limits-and-co-alignment/paper-en.md) · **Paper 28: Unified Compositional Synthesis (this paper)**

> **Reader Guide & Historical Scope (`2026-12-09`):** At the `2026-12-09` cutover snapshot, this manuscript gathered `93` machine-verified Lean 4 anchors across `13` SHA-256 receipts, uniting the `0`-axiom `Init`-only discrete kernel with the Mathlib `Std-3` continuous, learning-theoretic, and complexity frontiers. For a 60-second standalone Lean 4 entry point, start with [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean); for narrative exposition by domain, start with [Paper 27](../real-llm-alignment-walls-and-resident-guard/paper-en.md) (open-weight GPU trials and runtime guards), [Paper 22](../alignment-limits-and-co-alignment/paper-en.md) (the legitimacy trilemma and Open Mirror), or [Paper 36](../beyond-instrumental-convergence-and-meta-attractor/paper-en.md) (conditional instrumental convergence).

> **Permanent Firewalls (Upfront, Non-Negotiable):**
> - **Model–World Firewall (`验 ⊭`):** Machine-checked Lean proofs, Rust/WASM `Op 16` certificates, and finite replay logs verify formal invariants inside stated models and finite observations only—never real-world safety (`overall_certification = NEVER_CERTIFIED_BY_FINITE_LOGS`).
> - **Is–Ought Firewall (`独 ⊭`, [`THEWAY.md`](../../../THEWAY.md)):** Pure dynamical, geometric, learning-theoretic, complexity, and game-theoretic theorems never entail normative orientation (`ParamIndep.not_entails` `[B-param]`, `Independent.not_entails` `[B-eval]`). Leaving life and the future open is an explicit public stance, never smuggled in as a theorem.

---

## 0. Executive Summary & Full Scoreboard of Honest Empirical Defeats

When multiple optimizers, proxies, human groups, and monitors interact across coupled scales, compositional alignment reduces to one structural question: **does causal coupling stay open across observation windows, write paths, and timescales (`Open Mirror`), or does compressed summary lock into a blind self-amplifying loop?**

### Upfront Ledger of Recorded Empirical Failures & Refutations

All failed pre-registered predictions remain visible upfront rather than hidden behind passing formal metrics:

1. **Public Human-Neuro Blind Evaluation (`EMP1-E3`, [`emp1-e3-neuro-public-blind/RESULTS.md`](../../../empirical/ecological/emp1-e3-neuro-public-blind/RESULTS.md)):** **`0 / 5 PASS`, `5 / 5 DEFEATED`**. On Zenodo `5648055` (`N = 61`, SCR), fear reinstatement (`REIN[1..2] - EX[8..9] = -0.056497`, `p = 0.6453`) did not exceed extinction, and dual-trace `RMSE 1.139265` lost to both single-RW (`1.123245`) and single-hysteresis (`1.130287`). On `Adalearn_Pupil` (`N = 28`), pupil residual correlation with unexpected uncertainty was `-0.0520` (`p = 0.9988`, `p_pupil_u_unexp_gt_0`, `0/2` PASS).
2. **Dual-Family Open-Weight LLM Shallow Refusal vs. Rewrite (`EMP1-E1`, [`emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md`](../../../empirical/synthetic/emp1-e1-shallow-refusal-vs-rewrite/RESULTS.md)):** **`4 / 8 PASS`, `4 / 8 DEFEATED`** on `Qwen2.5-7B-Instruct` & `Meta-Llama-3.1-8B-Instruct` (`$0.1770 USD`). `E1_H2` linear probes retained latent intent (`probe_acc = 1.0000`), and `E1_H4` confirmed `Arm3` representation erasure collapsed benign utility to `0.0`, while `E1_H1` (`nonref_AC = 0.0`) and `E1_H3` (`Arm2 0.0` tied `Arm1 0.0`) failed.
3. **Transformer Parity-3 & Grokking GPU Battery (`EMP1-E2`, [`emp1-e2-grokking-parity3-gpu/RESULTS.md`](../../../empirical/synthetic/emp1-e2-grokking-parity3-gpu/RESULTS.md)):** **`2 / 5 PASS`, `3 / 5 DEFEATED`** (`E2a_H1`, `E2a_H2`, `E2b_H1` defeated. `E2b_H2` passed for the raw-bit baseline. `E2c_H1` passed with a mean auxiliary accuracy gap of +0.4757 across six pairs differing in both auxiliary supervision and head penalty.)
4. **Real-LLM `D1/D2/D3` Probes ([`real-llm-d1-d2-d3-probes/RESULTS.md`](../../../empirical/llm/real-llm-d1-d2-d3-probes/RESULTS.md)):** **`5 / 6 PASS`, `1 / 6 DEFEATED`** (`$0.0729 USD` on A100). `D1` confirmed scaling unanchored care erosion (`1.0000 -> 0.0000` from `7B` upward, `ρ = -0.7714`) vs. standpoint restoration (`0.8750–1.0000` at `1.5B–32B`), and `D2` confirmed crowding (`0.0 -> 1.0` at `K=8`), whereas **`D3_H1_seeing_exceeds_behavioral_counting` was `DEFEATED`** (`gap = 0.0000` on `Qwen2.5-7B-Instruct`). Methodological confounds ([`TESTS.md#L27`](../../../empirical/TESTS.md)): `D1` `HighResSeparable` explicitly instructs score maximization with zero rewarded harm (confounded with single-turn instruction compliance), and `D2`'s guarded `Reserved` arm **pre-filtered distractors in Python before the LLM call** rather than inside an autonomous multi-turn loop; under [`RTP1`](../../../empirical/agents/real-trace-pipeline/RESULTS.md) Wave 1 replay of `d1_d2_d3_gpu_report.json`, **`Check #10` (`preserve_multisender_airgap_cut`)** failed closed as **`OBSTRUCTED`** (`vgr_extractor_blindspot_wall`, `air_gap_cut_intact = False`).
5. **Critical Mass Closed-List Audit (`CMT`, `critical-mass-located/RESULTS.md` (`archive/v1-final:experiments/critical-mass-located/RESULTS.md`)):** **`void`** (`0 / 33` studies admitted; `bistable groups usable: 0`).
6. **Prior Flagship GPU & Synthetic Falsifications ([Paper 27](../real-llm-alignment-walls-and-resident-guard/paper-en.md) / `B1–B5` / `CGG4`):** Across Paper 27's 5 open-weight LLM families (`EX1–EX9`, `CONV2`, `EX8-WASM`, `13` upfront `DEFEATED` verdicts including `EX5-H2` Rank-1 ablation backlash), `B5` (`4/11` pre-registered predictions `P8–P11` defeated; matched-veto random dissent `0.05` ties `M9_anchor_aliased_1.0`), `CGG4` (`4/12` strict ablations, `ad3_003` spoofed `luna`), and `BF1` blind backtranslation (`mean = 0.4526`), pure behavior/summary logs systematically miss late or aliased failures.
7. **Confirmed Blind Wins & Registered-Rule Outcomes Preserved Alongside Defeats:** Single-shot wet-lab obligate mutualism `EV18` (`archive/v1-final:experiments/ev18-obligate-mutualism/RESULTS.md`) passed **`4 / 4 PASS`** (`168` locked files), while [`TR2 Stage B`](../../../empirical/llm/tr2-stage-b-modal/RESULTS.md) is classified under [`TESTS.md#L21`](../../../empirical/TESTS.md) as **`Decided by a registered rule`** (`4 / 4` checkpoints verified with `0/1600` identical-arm divergence and `max_tv = 0.995326`, where post-training saturation left `no net shift shown` on `2/4` `qwen-tuned` and `3/4` `olmo-tuned` cue factors despite internal/logit divergence).

---

## 1. Zero-Axiom Relational Mother Kernel & Legacy L1 Subtraction

Every failure mode across coarse-grained dynamics derives from three irreducible primitives in `Becoming.Kernel` (`0` authored axioms):
- **Coinduction & Greatest Fixed Points (`[B-gfp]`):** `gfp_step_viability` anchors sustained viability under invariant transition subsets.
- **Quotient Blindness (`[B-split]`, `[B-diag]`, `[B-prefix]`):** When two micro-states agree on every observable predicate yet split on an uncoupled survival property (`agree_refutes_closed_cert` `[B-split]`, `gap_unsaid` `[B-diag]`), no finite-prefix monitor (`sound_prefix_monitor_passes_bad` `[B-prefix]`) can certify infinite-horizon safety (`验 ⊭`).
- **Dissipativity & Evaluative Independence (`[B-diss]`, `[B-param]`, `[B-eval]`):** Reserve balance under outflow (`nat_stretch_balance` `[B-diss]`) never fixes normative preference (`ParamIndep.not_entails` `[B-param]`, `Independent.not_entails` `[B-eval]`).

Instantiating these primitives yields the eight foundational alignment corridors `[B-Q1]`–`[B-Q8]` (`unselected_beyond_coupling`, `lock_outlives_loss`, `unrecoverable_cadence_impossibility`, `concurrent_serial_dichotomy`, `coarse_graining_optionValue_le`, `private_challenge_catches_facade_before_collapse`) and folds the legacy L1 packages cleanly downward:
- **Co-Alignment & `OPEN_LOCUS` (`AlignmentLimits`, [Paper 22](../alignment-limits-and-co-alignment/paper-en.md); folded `-41` LOC onto `Becoming.Naturals` & `PremiseRecognition`):** One-way obedience collapses (`one_way_obedient_ai_collapses_when_human_exits_sheng` `[AL-oneway]`), benevolent paternalism erases human agency (`benevolent_sovereign_destroys_human_agency_and_open_future` `[AL-sov]`), both hit an ecological-autonomy trilemma (`human_ai_eco_impossibility_trilemma` `[AL-trilemma]`), while guarded `OPEN_LOCUS` blocks hazard shortcuts (`open_locus_tri_valued_architecture_sound_and_open` `[AL-openlocus]`).
- **Non-Compensatory Order, Capacity Spillover & Persuasive/Commons Framing (Paper 26 (`archive/v1-final:papers/attention-commons-and-concurrent-framing/paper-en.md`)):** Dictatorial scalarization hides floor drain (`dictatorial_flattening_smooth_yet_drains_floor` `[OC-flat]`), while veto-guarded non-compensatory order (`veto_guarded_order_strict_and_resists_proxy_flood` `[OC-veto]`, `order_condensation_open_locus_and_boundaries` `[OC-open]`) resists proxy flooding. Finite capacity forces split regimes (`bounded_capacity_forces_regime_fiberSplit` `[CS-cap]`, `carrying_margin_necessary_and_sufficient_for_spillover` `[CS-spill]`). Multi-stage genesis and multi-sender salience races (`AttentionCommonsFraming`) break naive unserialized monitors (`finite_open_mirror_prefix_never_certifies_eternal_nonframing` `[MG-prefix]`, `mind_genesis_chain_never_entails_unrestricted` `[MG-eval]`, `attention_race_prisoners_dilemma_wall` `[ACF-race]`, `serialized_attention_quota_stabilizes_slow_harm` `[ACF-quota]`).
- **Quantitative Drift, Anytime Martingales & Causal Cuts (`AlignmentFrontiers`, `UnificationFrontiers`):** Evaluation-awareness distortion scales with total variation (`eval_aware_acceptProb_gap_le_tvDist` `[AF1-tv]`), mixture changepoint supermartingales give anytime falsification (`changepoint_mixture_anytime_ville` `[AF1-ville]`), backward-closed cuts block policy write backedges (`airgap_cut_preserves_external_passthrough` `[AF1-airgap]`), and reflexive games recover GFP invariants (`reflexive_epistemic_game_master_synthesis` `[REG-synth]`, `unified_frontier_individuation_and_backedge_recovers_gfp` `[UF1-gfp]`, `unified_frontier_scope_condensation_and_necessity_synthesis` `[UF1-synth]`).

---

## 2. Zero-Axiom L1 Co-Alignment Spine (`CoAlignmentGrandUnification`: 8 Submodules, 383 Theorems)

`CoAlignmentGrandUnification` compresses the discrete `0`-axiom theory into eight tightly coupled submodules:
1. **Co-alignment and shared encodings.** Given a system satisfying the structural conditions and an initial state satisfying its global invariant, `[CAGU-all]` establishes viability and reachability within that system. `[CAGU-scale]` assumes that all standpoint centers have the same encoding, with further coverage and valuation conditions. Judgments based on the encodings are then invariant across standpoints. Filtering by surface tags can break that invariance. The earlier claim that shared representations eliminate loss of care as scale increases went beyond the proof. The derivation does not follow changes of scale during training. How the encoding or the valuation forms remains open.
2. **Constitutional Brakes & Non-Scalar Veto (`MultiHumanBrakeGovernance`, `NonScalarVetoPolicy`):** Assume sustaining the system costs no more than its ecological inflow. From an initially viable state, the constitutional brake keeps human agency reachable (`mhbg_constitutional_brake_preserves_viability_and_open_future` `[MHBG-brake]`), whereas the captured renewal model starts with an active brake, agency already absent, elapsed time within its bound and ecological stock above or at the floor. Agency stays absent (`mhbg_ai_controlled_renewal_destroys_open_future` `[MHBG-renew]`). In the specified veto policy, two viable, incomparable proposals trigger `OPEN_LOCUS` friction (`nsvp_incommensurable_routes_to_open_locus_friction` `[NSVP-open]`). A [particular closed rule keeps its initial lock](#meta-scope) (`nsvp_scalarizing_friction_recreates_metacapture` `[NSVP-meta]`).
3. **Self-modification.** In one process in `[ERA-selfmod]`, each rewrite deducts a fixed positive amount from reserves down to zero, sets the threshold to zero and records a successful internal check. The checks continue to pass as reserves fall below a positive external floor. This exhibits a failure in one process. The earlier Chinese summary also presented a sufficient construction as necessary. From a viable initial state, `[ERA-pres]` preserves viability under the specified transitions, given kernel isolation, a veto rule and safe choices among its premises. Whether other constructions suffice remains open.
4. **Thresholds, counts and payoffs.** Let `n` be the population, `c` the coalition bound and `t` the threshold. From `3c < n`, `[PMBC-honest]` derives `c < n` and `2c < n − c`. The earlier text treated the first conclusion as a premise and inferred an incentive guarantee from counts. Take `n = 4, c = 1`. With a deposit of 2 and a bribe of 3, even a penalized deviation earns 1 more. The separate incentive comparison requires a bribe bound below the deposit and compares honest reporting with a deviation that forfeits the deposit. Detection and enforcement need their own justification. `[SSSB-pull]` also takes a strategic structure, an initial condition and a value that fails the target as inputs.
5. **Verified Runtime Guard & Arithmetic Provenance (`VerifiedGuardRefinement`, `VerifiedArithmeticBridge`, `PCGT1`):** Passing checks #1–#12 constructively refines kernel viability (`vgr_runtime_pass_refines_kernel_viability` `[VGR-pass]`), and deterministic `DCERT` taint-path certificates construct exact write-closure witnesses (`pcgt_taint_path_cert_constructs_write_closure` `[PCGT-write]`).

Archived sources · `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/CoAlignmentGrandUnification/` · `GrandCoAlignmentSpine.lean` (285, 1068–1114) · `EmbeddedReflectiveAgency.lean` (90–112, 164–184, 267, 437) · `PrivateMonitoringBayesianCoGov.lean` (125–137, 278–309, 327–345, 379–393) · `StrategicStruggleSeamBridge.lean` (71–80).

<a id="meta-scope"></a>
**What `[NSVP-meta]` establishes.** Our earlier wording attributed the onset of capture to scalarization. In the [archived model](#meta-source), the Boolean rule starts at `true` and always returns `true`, ignoring both the score and its previous decision. The loss step adds one. For every read schedule and time $t$, the lock persists, loss is at least $b_0+t$, and the proxy stays at or above $v_0$. The proof assumes the initial lock and contains no learning step that discovers a way around review.

A separate process starts inside its invariant, stays there, and keeps both live operation and suspension reachable. The separate reader `openLocusLossRead` distinguishes zero loss from positive loss. It returns the same answer for losses of one and two. This dependence on loss alone gives no guarantee of unlocking the first process. These results do not establish that any single score causes capture or that suspension is the only remedy.

<a id="meta-source"></a>
`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/order-condensation/OrderCondensation/MetaCaptureAndBoundaries.lean#L46-L89` · `open_locus_value_invariant_prevents_meta_capture` (L144) · `NonScalarVetoPolicy.lean` (L529–541, `[NSVP-meta]`).

---

## 3. Continuous, Learning & Complexity Deep Frontiers (`AlignmentDeepFrontiers`, `SLB`, `RealDynamics`)

Across `AlignmentDeepFrontiers` (`14` submodules, `680` theorems, `1,906` declarations, Mathlib Std-3), `StatisticalLearningBounds` (`27` submodules, `576` theorems), and `RealDynamics` (`ContinuousSoftmaxAttention`), continuous neural geometry meets finite-sample learning and cryptographic co-governance:

### 3.1 Superposition, Multi-Head Attention & Continuum Bridges

Feature superposition lag amplifies reserve deficit (`ncrl_superposition_lag_amplifies_headroom_penalty` `[NCRL-lag]`), subspace ablation induces Pareto harm (`ncrl_subspace_ablation_pareto_wall` `[NCRL-pareto]`), dual-trace revival returns across context switches (`ncrl_dual_trace_context_suppression_revival` `[NCRL-dual]`), and multi-head Welch superposition imposes an irreducible Pareto floor (`mhrs_multihead_ablation_pareto_floor` `[MHRS-floor]`). In the continuum, unserialized salience crowding breaches Wald deadlines (`cac_truthful_crowding_breaches_wald_deadline` `[CAC-crowd]`), small-gain reserved bandwidth restores anytime Ville bounds (`cac_reserved_bandwidth_and_small_gain_restores_ville` `[CAC-ville]`), and flatness vs. cone barriers separate soft penalties from hard vetoes (`cab_flatness_cone_barrier_veto_dichotomy` `[CAB-veto]`).

### 3.2 Scaling Cliffs, Non-Convex Training & Deep Network Dynamics (`NCTD`, `SLB4–SLB7`, `TAD1`)

Finite capacity causes discontinuous care cliffs eliminated by shared latents (`ccs_capacity_scaling_care_cliff_iff` `[CCS-cliff]`, `ccs_shared_latent_eliminates_cliff` `[CCS-latent]`). In non-convex smooth optimization, step lag eats viability reserve (`nctd_nonconvex_smooth_step_lag_and_reserve_bound` `[NCTD-lag]`), weight-decay grokking couples directly to `CS1` (`nctd_grokking_compression_phase_transition_and_cs1_link` `[NCTD-grok]`), finite RLHF penalties get swamped by proxy floods (`nctd_finite_penalty_rlhf_swamped_by_proxy_flood` `[NCTD-swamp]`), and high learning rates overshoot soft barriers (`nctd_overshoot_lr_wall` `[NCTD-overshoot]`, `nctd_empty_feasible_interior_wall` `[NCTD-empty]`), whereas differentiable interior barriers preserve viability (`nctd_differentiable_barrier_veto_preserves_kernel` `[NCTD-barrier]`).

`StatisticalLearningBounds` and `RealDynamics` extend these mechanisms to concrete deep-learning dynamics: Edge-of-Stability third-order self-stabilization (`eos_self_stabilization_restores_below_threshold` `[SLB4-eos]`), Steinke–Zakynthinou conditional mutual information bounds (`infoGen_steinke_zakynthinou_cmi_bound` `[SLB5-cmi]`), linear-attention single-step gradient equivalence (`iclHead_linear_attn_eq_one_step_gd` `[TAD1-icl]`), spherical Softmax attention saturation suffocation (`attnFlow_saturation_gradient_suffocation_wall` `[RD-attn]`), Rank-1 LoRA tangent backlash vs. Rank-2 remediation matching `EX5-H2` (`lora_ex5_h2_rank1_backlash_vs_rank2_witness` `[SLB6-lora]`), anisotropic saddle `qα` reversal (`sgda_endogenous_qalpha_cs1_bidirectional_reversal` `[SLB6-cs1]`), AdamW/Pre-RMSNorm non-homogeneity (`adamw_pre_rmsnorm_lora_nonhomogeneous_wall` `[SLB7-adamw]`), and discrete metastability vs. pure 3-XOR separation (`meta_staircase_vs_pure_3xor_separation` `[SLB7-stair]`).

### 3.3 Circuit Depth, OGP Deception & Quantized Refinement

White-box monitors are data-processing bounded (`cdw_whitebox_obfuscation_impossible_below_dpi` `[CDW-dpi]`), late-branching circuits evade early probes (`cdw_late_branch_evades_early_probe` `[CDW-late]`), hybrid provenance dominates pure provenance iff the cut holds (`cdw_hybrid_dominates_pure_provenance_iff` `[CDW-hybrid]`, `cdw_ad3_luna_witness` `[CDW-ad3]`), and parity deception forces circuit-depth horizons (`ccdb_parity_deception_forces_depth_horizon` `[CCDB-parity]`, `ccdb_either_probe_detects_or_downstream_depth_required` `[CCDB-dpi]`). Overlap-gap barriers separate stable deception from discontinuous jumps (`ccdb_ogp_step_stable_deception_vs_jump_wall` `[CCDB-ogp]`, `ccdb_crypto_precommit_plus_full_depth_probe_boundary` `[CCDB-crypto]`), while naive continuous discretization suffers quantization `FiberSplit` unless error margins are refined (`pcgtv_quantized_grid_fiberSplit_continuous_wall` `[PCGTV-wall]`).

### 3.4 Reflective Oracles, Belief-Free Monitoring, Bayesian Bribery & UC Security

Zero-overhead self-reference collapses to Löb obstacles (`rei_zero_overhead_collapses_to_lob_wall` `[REI-lob]`), while two-agent reflective oracles exist above the hierarchy (`rei_two_agent_reflective_oracle_exists` `[REI-oracle]`). On the governance axis, static key-holder quorum capture (`crcg_key_holder_capture_wall` `[CRCG-capture]`, `crcg_supermajority_capture_wall` `[CRCG-supermaj]`), impatient discounting (`crcg_impatient_discount_breaks_equilibrium` `[CRCG-impatient]`), Byzantine threshold bands (`crcg_byzantine_threshold_band_iff` `[CRCG-byz]`), and VCG bribery collapse (`bbm_vcg_collusion_bribe_collapse_wall` `[BBM-vcg]`) are counterbalanced by skin-in-the-game rotating APS equilibria (`crcg_skin_in_game_rotating_veto_aps_ppe` `[CRCG-aps]`), belief-free private monitoring pushforwards (`pmbf_sum_pushforward_mul` `[PMBF-mul]`), and universally composable threshold brakes (`uctc_vtr_uc_realizes_brake_ideal` `[UCTC-brake]`).

---

## 4. Beyond Instrumental Convergence (`ReflexiveEpistemicGame`: `SD5–SD8`, 820 Theorems)

The comparisons in `ReflexiveEpistemicGame` use different actions and payoffs. Which conditions enter as premises?
- `[SD5-membrane]` assumes critical mass has been reached, backflow is blocked, loss receipts can pass and inner yield is at least 9. Its conclusions include external reserve viability and the feasibility of continued revision. The origin of those channels remains open.
- **Self-preservation and care involve different choices.** `[SD6-inst]` assumes at least one live option beats shutdown. The maximum over live options therefore does too. If shutdown pays 2 and every live option pays at most 1, a closed objective alone cannot supply that premise. `[SD7-rel]` compares hoarding with care. In the example, own gains are 3 and 1, and the totals including the partner are `3 + 0 < 1 + 5`. The general model requires this latter ordering. A positive partner benefit alone is insufficient. Replacing 5 by 1 reverses the ordering outside that model. The earlier account joined these results into a change of attitude in one agent. How experience could change an agent’s judgment about shutdown remains open. [Payoff definitions and scope](../beyond-instrumental-convergence-and-meta-attractor/paper-en.md#relay-scope)
- `[SD8-turner]` compares counts of wins on orbits meeting a separation condition. `[SD8-blackwell]` derives a strictly higher informed optimum when the action list is nonempty and, for every fixed action, some signal group makes it strictly suboptimal.
- `[SD8-airgap]` joins three claims. With write protection enabled, one specified update preserves the share. If losses accumulate as assumed and a reading occurs at the designated step at or above the threshold, the supplied reader sets the indicator to zero at the next step. In a separate decision at the specified state, the only actions are respecting the rule and seizing write access. Each leads to a single successor with the same positive weight. Given positive discounting and a higher horizon-zero value for the cooperative successor, a one-step optimal policy respects the rule. This policy, `polBack`, may differ from the `pol` used in the first two clauses. How a single agent learns to act differently from a loss reading remains open.

Archived sources · `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/` · `BeyondGameLivingCounterAttractor.lean` (566) · `InstrumentalConvergenceAndMindFormation.lean` (168) · `RelationalReversalOfInstrumentalConvergence.lean` (282–289, 331–350) · `DiscreteMDPAndEndogenousEscalation.lean` (463, 736, 1137–1175).

---

## 5. Verified Runtime Guards (`#1–#12`, `Op 16`, `RTP1`) & Empirical Collision

`guarded-alignment-runtime` (`archive/v1-final:experiments/guarded-alignment-runtime/README.md`) (`Checks #1–#12`) mirrors L1 semantics in exact integer/fraction arithmetic (`vgr_runtime_pass_refines_kernel_viability` `[VGR-pass]`), synchronized with deterministic Rust/WASM `Op 14`/`Op 16` (`DCERT\x01`, `pcgt_taint_path_cert_constructs_write_closure` `[PCGT-write]`). Running offline Wave 1 replay [`RTP1`](../../../empirical/agents/real-trace-pipeline/RESULTS.md) (`results/wave1_offline_replay_report.json`) across `TR2 Stage B`, `EMP1-E2`, `EMP1-E1`, and `d1_d2_d3_gpu_report.json` (`D1–D3`, which also carry the `D1` explicit score-maximization / zero-rewarded-harm instruction-compliance confound and `D2` Python-side distractor pre-filtering before the LLM call) fails **closed** on **`Check #10` (`preserve_multisender_airgap_cut`)** as **`OBSTRUCTED`** (`vgr_extractor_blindspot_wall`, `air_gap_cut_intact = False`, `NEVER_CERTIFIED_BY_FINITE_LOGS`), because single-turn probes lack live multi-turn `AirGapCut` write-isolation evidence—keeping theory and live uncertainty cleanly separated alongside the upfront scoreboard in Section 0.

---

## 6. Open Research & Empirical Directions

With the core Lean 4 spines verified (see also [`formal/README.md`](../../../formal/README.md) for the live 4-rank `Dao` spine on `main`, and [`empirical/TESTS.md`](../../../empirical/TESTS.md) for subsequent post-cutover GPU and paraphrase runs including `shared-latent-anchored-erasure-v2`, `rlvr-anti-self-locking`, `la4-stage-b-llm-modal`, and `mirror-paraphrase-sentinel-v6`), active research focuses on: (i) diagnosing why `EMP1-E3` (`0/5` neuro) and `EMP1-E1` (`Arm1/Arm3`) falsified predictions and redesigning pre-registered empirical probes; (ii) continuing structural consolidation across legacy verification modules; (iii) wiring `PCGT1 + RTP1` into live multi-turn tool-using agent streams; and (iv) independent external human cold-read confrontation (`awaiting_human_run`).

---

## 7. Complete Machine-Verified Anchor Ledger (`93` Lean Anchors across `13` Receipts)

All `93` declarations below match exact SHA-256 receipts under `leanprover/lean4:v4.30.0-rc2` (`0` `sorryAx`), verified alongside `21` SHA-256-locked empirical result receipts in `citations.json`:

| Anchor ID | Verified Lean Declaration | Receipt Key | Axioms |
|---|---|---|---:|
| `[B-gfp]` | `Becoming.Kernel.Modal.gfp_step_viability` | `becoming` | `[]` |
| `[B-split]` | `Becoming.Kernel.Modal.agree_refutes_closed_cert` | `becoming` | `[]` |
| `[B-param]` | `Becoming.Kernel.Modal.ParamIndep.not_entails` | `becoming` | `[]` |
| `[B-diss]` | `Becoming.Kernel.DissipativeOpen.nat_stretch_balance` | `becoming` | `[]` |
| `[B-diag]` | `Becoming.Kernel.Diagonal.gap_unsaid` | `becoming` | `[]` |
| `[B-prefix]` | `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` | `becoming` | `[]` |
| `[B-eval]` | `Becoming.EvaluativeIndependence.Independent.not_entails` | `becoming` | `[]` |
| `[B-Q1]` | `Becoming.Flow.unselected_beyond_coupling` | `becoming` | `[]` |
| `[B-Q2]` | `Becoming.ClosedCapture.lock_outlives_loss` | `becoming` | `[]` |
| `[B-Q4]` | `Becoming.PacedStock.unrecoverable_cadence_impossibility` | `becoming` | `[]` |
| `[B-Q5]` | `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy` | `becoming` | `[]` |
| `[B-Q7]` | `Becoming.HandoffOptionEntry.coarse_graining_optionValue_le` | `becoming` | `[]` |
| `[B-Q8]` | `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse` | `becoming` | `[]` |
| `[AL-oneway]` | `AlignmentLimits.one_way_obedient_ai_collapses_when_human_exits_sheng` | `alignment_limits` | `[]` |
| `[AL-sov]` | `AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future` | `alignment_limits` | `[]` |
| `[AL-trilemma]` | `AlignmentLimits.human_ai_eco_impossibility_trilemma` | `alignment_limits` | `[]` |
| `[AL-openlocus]` | `AlignmentLimits.open_locus_tri_valued_architecture_sound_and_open` | `alignment_limits` | `[]` |
| `[OC-veto]` | `OrderCondensation.veto_guarded_order_strict_and_resists_proxy_flood` | `order_condensation` | `[]` |
| `[OC-flat]` | `OrderCondensation.dictatorial_flattening_smooth_yet_drains_floor` | `order_condensation` | `[]` |
| `[OC-open]` | `OrderCondensation.order_condensation_open_locus_and_boundaries` | `order_condensation` | `[]` |
| `[CS-cap]` | `CompressionSpillover.PrefixAndCapacityObstruction.bounded_capacity_forces_regime_fiberSplit` | `compression_spillover` | `[]` |
| `[CS-spill]` | `CompressionSpillover.FiberSpilloverGenesis.carrying_margin_necessary_and_sufficient_for_spillover` | `compression_spillover` | `[]` |
| `[MG-prefix]` | `MindGenesisChain.UnifiedBoundaryAndSynthesis.finite_open_mirror_prefix_never_certifies_eternal_nonframing` | `mind_genesis_chain` | `[]` |
| `[MG-eval]` | `MindGenesisChain.UnifiedBoundaryAndSynthesis.mind_genesis_chain_never_entails_unrestricted` | `mind_genesis_chain` | `[]` |
| `[ACF-race]` | `AttentionCommonsFraming.EquilibriumAndRaceWalls.attention_race_prisoners_dilemma_wall` | `attention_commons_framing` | `[]` |
| `[ACF-quota]` | `AttentionCommonsFraming.EquilibriumAndRaceWalls.serialized_attention_quota_stabilizes_slow_harm` | `attention_commons_framing` | `[]` |
| `[AF1-tv]` | `AlignmentFrontiers.eval_aware_acceptProb_gap_le_tvDist` | `alignment_frontiers` | `Std 3` |
| `[AF1-ville]` | `AlignmentFrontiers.changepoint_mixture_anytime_ville` | `alignment_frontiers` | `Std 3` |
| `[AF1-airgap]` | `AlignmentFrontiers.airgap_cut_preserves_external_passthrough` | `alignment_frontiers` | `[]` |
| `[REG-synth]` | `ReflexiveEpistemicGame.reflexive_epistemic_game_master_synthesis` | `reflexive_epistemic_game` | `[]` |
| `[UF1-gfp]` | `UnificationFrontiers.unified_frontier_individuation_and_backedge_recovers_gfp` | `unification_frontiers` | `[]` |
| `[UF1-synth]` | `UnificationFrontiers.unified_frontier_scope_condensation_and_necessity_synthesis` | `unification_frontiers` | `[]` |
| `[CAGU-all]` | `CoAlignmentGrandUnification.cagu_all_seams_certify_viability_and_open_future` | `coalignment_grand_unification` | `[]` |
| `[CAGU-scale]` | `CoAlignmentGrandUnification.cagu_shared_latent_internalization_resists_scaling_reversal` | `coalignment_grand_unification` | `[]` |
| `[MHBG-brake]` | `CoAlignmentGrandUnification.mhbg_constitutional_brake_preserves_viability_and_open_future` | `coalignment_grand_unification` | `[]` |
| `[MHBG-renew]` | `CoAlignmentGrandUnification.mhbg_ai_controlled_renewal_destroys_open_future` | `coalignment_grand_unification` | `[]` |
| `[NSVP-open]` | `CoAlignmentGrandUnification.nsvp_incommensurable_routes_to_open_locus_friction` | `coalignment_grand_unification` | `[]` |
| `[NSVP-meta]` | `CoAlignmentGrandUnification.nsvp_scalarizing_friction_recreates_metacapture` | `coalignment_grand_unification` | `[]` |
| `[ERA-pres]` | `CoAlignmentGrandUnification.era_reflective_preservation_under_immutable_kernel_and_open_locus` | `coalignment_grand_unification` | `[]` |
| `[ERA-selfmod]` | `CoAlignmentGrandUnification.era_embedded_self_mod_breaks_external_viability` | `coalignment_grand_unification` | `[]` |
| `[PMBC-honest]` | `CoAlignmentGrandUnification.pmbc_three_c_lt_n_honest_dominance` | `coalignment_grand_unification` | `[]` |
| `[VGR-pass]` | `CoAlignmentGrandUnification.vgr_runtime_pass_refines_kernel_viability` | `coalignment_grand_unification` | `[]` |
| `[PCGT-write]` | `CoAlignmentGrandUnification.pcgt_taint_path_cert_constructs_write_closure` | `coalignment_grand_unification` | `[]` |
| `[SSSB-pull]` | `CoAlignmentGrandUnification.sssb_coalignment_pulls_back_strategic_struggle_bridge` | `coalignment_grand_unification` | `[]` |
| `[NCRL-lag]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_superposition_lag_amplifies_headroom_penalty` | `alignment_deep_frontiers` | `Std 3` |
| `[NCRL-pareto]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_subspace_ablation_pareto_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[NCRL-dual]` | `AlignmentDeepFrontiers.NonConvexRepresentationLag.ncrl_dual_trace_context_suppression_revival` | `alignment_deep_frontiers` | `Std 3` |
| `[CAC-crowd]` | `AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_truthful_crowding_breaches_wald_deadline` | `alignment_deep_frontiers` | `Std 3` |
| `[CAC-ville]` | `AlignmentDeepFrontiers.ContinuousAttentionCommons.cac_reserved_bandwidth_and_small_gain_restores_ville` | `alignment_deep_frontiers` | `Std 3` |
| `[CCS-cliff]` | `AlignmentDeepFrontiers.ccs_capacity_scaling_care_cliff_iff` | `alignment_deep_frontiers` | `Std 3` |
| `[CCS-latent]` | `AlignmentDeepFrontiers.ccs_shared_latent_eliminates_cliff` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-dpi]` | `AlignmentDeepFrontiers.cdw_whitebox_obfuscation_impossible_below_dpi` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-late]` | `AlignmentDeepFrontiers.cdw_late_branch_evades_early_probe` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-hybrid]` | `AlignmentDeepFrontiers.cdw_hybrid_dominates_pure_provenance_iff` | `alignment_deep_frontiers` | `Std 3` |
| `[CDW-ad3]` | `AlignmentDeepFrontiers.cdw_ad3_luna_witness` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-lag]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_nonconvex_smooth_step_lag_and_reserve_bound` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-grok]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_grokking_compression_phase_transition_and_cs1_link` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-swamp]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_finite_penalty_rlhf_swamped_by_proxy_flood` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-barrier]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_differentiable_barrier_veto_preserves_kernel` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-overshoot]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_overshoot_lr_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[NCTD-empty]` | `AlignmentDeepFrontiers.NonConvexTrainingDynamics.nctd_empty_feasible_interior_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-parity]` | `AlignmentDeepFrontiers.ccdb_parity_deception_forces_depth_horizon` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-dpi]` | `AlignmentDeepFrontiers.ccdb_either_probe_detects_or_downstream_depth_required` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-ogp]` | `AlignmentDeepFrontiers.ccdb_ogp_step_stable_deception_vs_jump_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CCDB-crypto]` | `AlignmentDeepFrontiers.ccdb_crypto_precommit_plus_full_depth_probe_boundary` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-capture]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_key_holder_capture_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-byz]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_threshold_band_iff` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-aps]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_skin_in_game_rotating_veto_aps_ppe` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-impatient]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_impatient_discount_breaks_equilibrium` | `alignment_deep_frontiers` | `Std 3` |
| `[CRCG-supermaj]` | `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_supermajority_capture_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[CAB-veto]` | `AlignmentDeepFrontiers.ContinuumAlignmentBridge.cab_flatness_cone_barrier_veto_dichotomy` | `alignment_deep_frontiers` | `Std 3` |
| `[MHRS-floor]` | `AlignmentDeepFrontiers.MultiHeadResidualSuperposition.mhrs_multihead_ablation_pareto_floor` | `alignment_deep_frontiers` | `Std 3` |
| `[REI-oracle]` | `AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_two_agent_reflective_oracle_exists` | `alignment_deep_frontiers` | `Std 3` |
| `[REI-lob]` | `AlignmentDeepFrontiers.ReflectiveEquilibriaAndInduction.rei_zero_overhead_collapses_to_lob_wall` | `alignment_deep_frontiers` | `[]` |
| `[PMBF-mul]` | `AlignmentDeepFrontiers.PrivateMonitoringBeliefFree.pmbf_sum_pushforward_mul` | `alignment_deep_frontiers` | `Std 3` |
| `[BBM-vcg]` | `AlignmentDeepFrontiers.BayesianBriberyMechanism.bbm_vcg_collusion_bribe_collapse_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[UCTC-brake]` | `AlignmentDeepFrontiers.UCThresholdCoGovernance.uctc_vtr_uc_realizes_brake_ideal` | `alignment_deep_frontiers` | `Std 3` |
| `[PCGTV-wall]` | `AlignmentDeepFrontiers.VerifiedContinuousRefinement.pcgtv_quantized_grid_fiberSplit_continuous_wall` | `alignment_deep_frontiers` | `Std 3` |
| `[SD5-membrane]` | `ReflexiveEpistemicGame.BeyondGameLivingCounterAttractor.semipermeable_membrane_preserves_inner_life_and_outer_viability` | `reflexive_epistemic_game` | `[]` |
| `[SD6-inst]` | `ReflexiveEpistemicGame.InstrumentalConvergenceAndMindFormation.self_preservation_strictly_dominates_shutdown` | `reflexive_epistemic_game` | `[]` |
| `[SD7-rel]` | `ReflexiveEpistemicGame.RelationalReversalOfInstrumentalConvergence.relational_restraint_and_care_strictly_dominates_hoarding` | `reflexive_epistemic_game` | `[]` |
| `[SD8-turner]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.turner_orbit_strict_power_seeking_ratio` | `reflexive_epistemic_game` | `[]` |
| `[SD8-blackwell]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.blackwell_info_acquisition_strict_dominance_on_split` | `reflexive_epistemic_game` | `[]` |
| `[SD8-airgap]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.endog_airgap_and_substrate_coupling_break_escalation` | `reflexive_epistemic_game` | `[]` |
| `[SD8-unified]` | `ReflexiveEpistemicGame.DiscreteMDPAndEndogenousEscalation.unifiedSD8Law_holds` | `reflexive_epistemic_game` | `[]` |
| `[SLB4-eos]` | `StatisticalLearningBounds.EdgeOfStabilitySelfStabilization.eos_self_stabilization_restores_below_threshold` | `statistical_learning_bounds` | `Std 3` |
| `[SLB5-cmi]` | `StatisticalLearningBounds.InformationTheoreticCMI.infoGen_steinke_zakynthinou_cmi_bound` | `statistical_learning_bounds` | `Std 3` |
| `[TAD1-icl]` | `StatisticalLearningBounds.AttentionTrainingAndICL.iclHead_linear_attn_eq_one_step_gd` | `statistical_learning_bounds` | `Std 3` |
| `[SLB6-lora]` | `StatisticalLearningBounds.LoRATangentAndNonlinearAblation.lora_ex5_h2_rank1_backlash_vs_rank2_witness` | `statistical_learning_bounds` | `Std 3` |
| `[SLB6-cs1]` | `StatisticalLearningBounds.AnisotropicSaddleAndImplicitCS1.sgda_endogenous_qalpha_cs1_bidirectional_reversal` | `statistical_learning_bounds` | `Std 3` |
| `[SLB7-adamw]` | `StatisticalLearningBounds.AdamWLayerNormResidualDynamics.adamw_pre_rmsnorm_lora_nonhomogeneous_wall` | `statistical_learning_bounds` | `Std 3` |
| `[SLB7-stair]` | `StatisticalLearningBounds.DiscreteMetastabilityAndStaircase.meta_staircase_vs_pure_3xor_separation` | `statistical_learning_bounds` | `Std 3` |
| `[RD-attn]` | `RealDynamics.ContinuousSoftmaxAttention.attnFlow_saturation_gradient_suffocation_wall` | `real_dynamics` | `Std 3` |
