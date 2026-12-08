# `NativeStructuralBridges` (`AFP2`, `0`-Axiom `Init`-Only Native Lean 4 Bridges)

Native first-principles Lean 4 formalization inside `Becoming` (toolchain `leanprover/lean4:v4.30.0-rc2`, zero external dependencies, zero Mathlib, zero classical axioms) proving the structural theorems, quantitative discrete bounds, and sharp counterexample witnesses distilled from the 2026 external AI formal proof families recorded under Row `AFP1` (`sources/ai-formal-proofs-2026/`).

Rather than importing incompatible upstream `Mathlib` / Lean `v4.33`–`v4.34` proof trees, this package internalizes the core logical mechanisms directly atop `Becoming.Kernel.{Modal, DissipativeOpen, Enriched, Diagonal, FiniteCounting}` and `Becoming.FinitePrefixFirewall`.

## Modules

1. [`NativeStructuralBridges/MemorySampleFunnel.lean`](NativeStructuralBridges/MemorySampleFunnel.lean) *(OpenAI Family 140 mechanism)*
   - `nsb_bounded_intake_storage_bound`, `nsb_memory_sample_horizon_lower_bound`, `nsb_insufficient_horizon_cannot_reach_target`, `nsb_noiseless_memory_quotient_fiber_split`, `nsb_finite_memory_pigeonhole`, `nsb_finite_bit_memory_witness`.
2. [`NativeStructuralBridges/CyclicPermanence.lean`](NativeStructuralBridges/CyclicPermanence.lean) *(OpenAI Family 149 mechanism)*
   - `nsb_weaklyReversible_symmetric_reach`, `nsb_barrier_box_postFixed`, `nsb_barrier_box_gfp_permanence`, `nsb_cyclic_pair_positive_slack_permanence`, `nsb_one_way_drain_boundary_collapse`.
3. [`NativeStructuralBridges/SwitchingAndNonuniqueness.lean`](NativeStructuralBridges/SwitchingAndNonuniqueness.lean) *(OpenAI Families 152 & 363 mechanisms)*
   - `nsb_switching_preserved_by_conjugacy`, `nsb_coupled_cocycle_refutes_switching`, `nsb_no_conjugate_switching_model`, `nsb_two_admissible_runs_diverge`, `nsb_dissipative_conservation_not_unique`.
4. [`NativeStructuralBridges/ConeCompositionObstruction.lean`](NativeStructuralBridges/ConeCompositionObstruction.lean) *(OpenAI Families 272 & 222 mechanisms)*
   - `nsb_anti_diag_non_product_range`, `nsb_relaxed_square_not_entanglement_breaking`, `nsb_relaxed_cone_fiber_split`, `nsb_zero_slack_destroys_strict_margin`, `nsb_overloaded_sign_constraints_unsat`, `nsb_slack_regime_fiber_split`.
5. [`NativeStructuralBridges/LocalityAndComplexityFirewalls.lean`](NativeStructuralBridges/LocalityAndComplexityFirewalls.lean) *(OpenAI Family 274 + Anthropic `VP ≠ VNP` & `¬ ETH` firewalls)*
   - `nsb_xorParity_flipBit`, `nsb_incomplete_cone_blind_to_parity`, `nsb_incomplete_cone_fiber_split`, `nsb_bounded_depth_cone_cannot_compute_parity`, `nsb_vp_ne_vnp_not_entails_p_ne_np`, `nsb_not_eth_not_entails_p_eq_np`, `nsb_not_eth_not_entails_p_ne_np`, `nsb_parity_not_in_qac0_not_entails_p_ne_bqp`.
6. [`NativeStructuralBridges/LimitSubspaceAndTruncation.lean`](NativeStructuralBridges/LimitSubspaceAndTruncation.lean) *(Anthropic `ISP` + OpenAI Family 298 mechanisms)*
   - `nsb_finite_stage_has_nontrivial_invariant`, `nsb_bilateral_limit_no_nontrivial_biinvariant`, `nsb_finite_truncation_blind_to_full_invariant`.
7. [`NativeStructuralBridges.lean`](NativeStructuralBridges.lean) *(Root unified bundle + dual guard)*
   - `nsb_all_six_native_structural_pillars`, `nsb_dual_nonentailment_guard`.

## Rule 2 Scope & Epistemic Boundaries (`L1-discrete`, `验 ⊭`, `独 ⊭`)

- **What is proved locally with `0` axioms:** Every theorem in all 7 modules depends only on Lean `Init` + `Becoming.*` (`#print axioms` = `[]`), establishing the relational logic, discrete quantitative bounds, and finite/discrete witnesses natively.
- **What lies outside this package (`L2-continuous`):** Continuous `Mathlib` PDE, spherical Gaussian integral, real-valued Hilbert-space closure (`ℓ²`), and unitary `QAC⁰` Hadamard trace estimates remain documented at `sources/ai-formal-proofs-2026/` (`external_machine_checked_pending_human_peer_review`).
- **Dual firewalls (`FinitePrefixFirewall` & `ParamIndep`):** Finite runs never certify unbounded future dynamics (`验 ⊭`), and structural theorems never entail normative value (`独 ⊭`).
