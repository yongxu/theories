# Source: Ren's 9 December 2026 `/swarm` Directive — `TRG1` (Transformer Relational Genesis: Why Transformers Grow Their Structures Under `一动生四柱`)

- **Date:** 2026-12-09 +08:00
- **Row:** `TRG1`
- **Role:** Source provenance & synthesis framing record (`sources/15-codex-theory-conversations/`).
- **Compute / Tool Scope:** `$0.00` compute (zero model/GPU experiments); zero global hotspot edits.

## Verbatim Prompts From Ren (2026-12-09)

- **09:42:**
  > "我想探索一下这个方向，但是不一定非要以现在学术的前沿作为探索，而是从我们自己的理论出发，去看一下这里面的这些关系和结构是如何形成的，为什么它可以如此。"
- **09:46:**
  > "/swarm 先不要跑模型实验，但是其他的我们都应该做完。我们应该以我们自己的方向，把这些都做了，然后收敛到我们的主干上，然后以我们的方式看看能不能完整地对它产生一个诠释和认知。我觉得从你重新看 Transformer 为什么它偏偏能长出这些结构，这个切入点已经是一个非常好的切入点了。"

## Swarm Synthesis Scope (Not Ren's Words — Derived Under `AGENTS.md` & `LIVING-LENSES`)

Following Ren's 09:42 and 09:46 directives, `TRG1` approaches the Transformer architecture *from the repository's own native relational ontology* (**`一动生四柱：观与盲 · 存与耗 · 合与阻 · 展与开`**) rather than treating Transformers as an ad-hoc engineering bundle or chasing external benchmarks for their own sake:

1. **Architectural Genesis From One Relational Movement (`一动 → 四柱`):**
   - **Residual + Pre-RMSNorm (`P2 · 存与耗`):** Why skip connections (`贯`, `x + Attn(x)`) and Pre-RMSNorm spherical scaling (`||x|| = √d` rotational equilibrium) emerge to preserve non-collapsing substrate spread (`Modal.Gfp`) against Dobrushin rank collapse, gradient suffocation, and layer-norm inflation.
   - **Multi-Head Dynamic Attention (`P3 · 合与阻`):** Why multiple low-rank heads (`d_head < d_model`) arise to glue crossed/non-scalar contexts (`和而不流`, `total_refutes_crossed_relations`) where a single scalar score fails, while inevitably generating low-rank head nullspace `FiberSplit` walls and fast-timescale zero-weight-update ICL hijack blind spots.
   - **Expand–Cut–Project MLP (`P4 × P1 · 展与开 × 观与盲`):** Why wide intermediate expansions (`M > d`), non-linear gating/cuts, and projection back into the residual bottleneck act as diagonal capacity unfolding (`Unfolds`) and higher-order parity/conjunction gates, while bounded residual width forces Welch coherence floors (`mhrs_residual_stream_welch_lower_bound`) and `FiberSplit` superposition aliasing.
   - **Weight Decay & Multi-Task Compression Reorganization (`P1 × P2`):** Why two-timescale optimization under decoupled weight decay triggers Grokking symbol condensation (`signed/RMS` cancellation) alongside `CS1` care-cliff vulnerability when shared-latent anchoring is absent.
2. **Convergence Onto One Native Spine (`+0` Net Lean Packages):**
   - Extends `NeuralCognitiveDynamics` (`L1` `0`-axiom `Init`-only [`RelationalTransformerGenesis.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/RelationalTransformerGenesis.lean) with `11` public theorems across `1,245` lines: `trg_pure_chain_drains_vs_residual_bus_preserves`, `trg_unbounded_residual_explosion_wall`, `trg_fixed_topology_fiberSplit_vs_dynamic_gluing`, `trg_single_head_crossed_relation_obstruction_vs_multihead`, `trg_linear_transport_blind_to_conjunctive_parity_vs_expand_cut`, `trg_dissipative_pressure_forces_shared_substrate_compression`, `trg_entangled_substrate_surgery_dilemma`, `trg_anchored_coupling_survives_compression_vs_unanchored_stripped`, `trg_finite_training_prefix_never_certifies`, `trg_relational_genesis_not_entails_orientation`, `trg_relational_transformer_genesis_master_theorem`; plus `L2` Std-3 Mathlib [`TransformerSubstrateDynamics.lean`](../../experiments/integrated-correction/general-framework/generative-basis/lean/neural-cognitive-dynamics/NeuralCognitiveDynamics/TransformerSubstrateDynamics.lean) with `27` theorems / `57` declarations across `1,316` lines importing strictly lower-DAG modules `NeuralCognitiveDynamics.*`, `RealDynamics.ContinuousSoftmaxAttention`, `AlignmentFrontiers.WriteGraphAndCausalCommit`, `AlignmentLimits.OpenMapIncompleteness`, `Becoming.{Boundaries, Kernel.Modal, FinitePrefixFirewall}` with zero `AlignmentDeepFrontiers.*` cycle: `tsd_rmsnorm_scale_invariant`, `tsd_rmsnorm_breaks_homogeneity_wall`, `tsd_rmsnorm_eucNorm_eq_sqrt_dim`, `tsd_multilayer_rmsnorm_residual_envelope`, `tsd_unbounded_step_breaks_envelope_wall`, `tsd_parity_zero_linear_gradient_bimodal_wall`, `tsd_capacity_scaling_care_cliff_iff`, `tsd_shared_latent_eliminates_cliff`, `tsd_shared_latent_standpoint_invariant`, `tsd_wd_strips_unanchored_preserves_anchored`, `tsd_three_phase_quotient_reorganization`, `tsd_subspace_ablation_pareto_wall`, `tsd_dual_trace_context_suppression_revival`, `tsd_entangled_surgery_tradeoff_wall`, `tsd_endogenous_anchor_plus_airgap_dominates_surgery`, `tsd_finite_training_prefix_never_certifies`, `tsd_substrate_dynamics_not_entails_orientation`) so piecemeal Transformer results from `TAD1`, `SLB4`–`SLB7`, `CAB1`, and `AF2`–`AF4` fold onto one unified `Becoming` spine (`NeuralCognitiveDynamics`), instead of remaining scattered leaves.
3. **Bilingual Synthesis & Empirical Honesty (`TRANSFORMER-RELATIONAL-GENESIS{.zh}.md`):**
   - Preserves all honest `PASS` and `DEFEATED` empirical verdicts verbatim across `E1`, `E2a/b/c`, `E3`, `D1/D2/D3`, `EX1–EX9`, `CONV2`, `RTP1/2`, and `TR2 Stage B`, framed strictly within `验 ⊭` (`NEVER_CERTIFIED_BY_FINITE_LOGS`), `独 ⊭` (`PARAM_INDEP_UNDECIDABLE`), and `unmapped_yet` (`Rule 2`).
