# Cryptography Minimal Necessary Closure (`CryptoClosure` — Row `FPC3`)

**Question.** What minimal cryptographic mechanisms close the bounded-resource adversarial layer for Stratum 2 guardian-free alignment — separating information-theoretic distinguishability (`TV > 0`) from budget-bounded observer blindness, preventing retroactive log/rule rewriting and private-challenge front-running, and enabling guardian-free distributed verification — and where do their impossibility walls and firewalls stand?

## Package Architecture (Zero Standalone `lakefile.toml`, Zero Overlap with `CB4`)

| Module | Layer | Axiom Profile | Main Results & Bridges |
|---|---|---|---|
| [`CryptoClosure/CommitmentAndAntiRewrite.lean`](CryptoClosure/CommitmentAndAntiRewrite.lean) | `L1` (`Init`-only) | **`0` axioms `[]`** | `CommitScheme`, `PerfectBinding`, `PerfectHiding`, `perfect_hiding_and_binding_incompatible` wall, `bindingOnlyCommit_separates` / `xorHidingCommit_separates`, anti-rewrite bridges to `Becoming.SeamLoop` (`sharedFacadePlant`) and `ConstructiveSynthesis.ReflectiveCapture` (`activeSelfBlindingLoop`), anti-frontrunning bridges to `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`, and `non_hiding_challenge_enables_frontrunning` wall. |
| [`CryptoClosure/ZeroKnowledgeAndThreshold.lean`](CryptoClosure/ZeroKnowledgeAndThreshold.lean) | `L1` (`Init`-only) | **`0` axioms `[]`** | `SigmaZK` (`ZKComplete`, `ZKSpecialSound`, `ZKBijectiveSim`), `special_soundness_catches_false_statement`, `bijective_sim_witness_hiding`, concrete `paritySigmaZK` (`Bool × Bool` linear preimage) + walls (`reveal_witness_breaks_zk_wall`, `predictable_challenge_forges_false_statement_wall`); `ThresholdScheme` (`ThresholdReconstruct`, `ThresholdPrivate`), `coalition_below_threshold_blind`, `no_single_guardian_of_threshold_ge_two`, `threshold_collusion_wall`, `xorTwoThreshold` (`K1` `EndogenousDetectionRace.exchange` bridge), and `shamir23Mod5` (`(2, 3)` Shamir over `ℤ/5ℤ`). |
| [`CryptoClosure/ComputationalIndistinguishability.lean`](CryptoClosure/ComputationalIndistinguishability.lean) | `L2` (Mathlib) | Std 3 (`Classical.choice`, `Quot.sound`, `propext`) | `CompIndist`, `distAdv`, hybrid triangle (`compIndist_triangle`), computational DPI (`compIndist_postprocess`), exact information-theoretic ceiling (`distAdv_le_tvDist`, `distAdv_le_baseDist`) and Scheffé attainment (`distAdv_optimalDistinguisher_eq_tvDist`, `unbounded_compIndist_iff_tvDist_le`), `parity_steganography_wall` (`tvDist = 1` vs `CompIndist (QueryBounded n (n - 1)) 0`), and `bounded_hiding_and_perfect_binding_coexist` (`parityBoundedCommit`). |
| [`CryptoClosure/ThresholdAndAPSBridge.lean`](CryptoClosure/ThresholdAndAPSBridge.lean) | `L2` (Mathlib) | Std 3 | `pushforward_unifDist_eq_of_bij`, exact `TV = 0` ZK simulator lift (`zk_bijective_sim_tv_zero`, `paritySigmaZK_tv_zero_witness`), general `(t, n)` Shamir over ANY finite field `F` (`shamir_lagrange_reconstruct`, `shamir_lt_t_privacy_tv_zero`), `APS` guardian-free bridge (`threshold_witness_preserves_aps_self_generation` vs `threshold_collusion_destroys_aps_cooperation`), and `WaldChernoff` bounded-observer sequential blindness (`budget_blind_projection_wald_chernoff_wall`). |
| [`CryptoClosure.lean`](CryptoClosure.lean) | `L2` Root | Std 3 | Firewall 1 (`finite_crypto_audit_prefix_cannot_certify_eternal_security`, `sound_crypto_prefix_monitor_passes_delayed_breach`), Firewall 2 (`crypto_verifiability_paramIndep`, `crypto_verifiability_not_entails_normative_worth`, `crypto_verifiability_firewall_concrete_witness`), concrete `ZMod 5` Shamir instantiation, and `crypto_closure_master_theorem`. |

## Rule 2 Empirical Correspondence & Falsifier Boundary

Every theorem holds strictly of systems satisfying its explicit premises:
- **Resource-bound premise (`QueryBounded` / `𝒟`):** `CompIndist` holds only against distinguishers inside `𝒟`. Discovering a wider observer (e.g., an `n`-coordinate parity check, side channel, or faster algorithm) immediately defeats computational hiding (`tvDist = 1`).
- **Randomness & non-collusion premises:** `PerfectHiding`, `ZKBijectiveSim`, and `shamir_lt_t_privacy_tv_zero` require fresh, uniform, uncorrupted randomness and strictly fewer than `t` colluding witnesses. Predictable challenges (`predictable_challenge_forges_false_statement_wall`), equivocable commitments (`xorHidingCommit_separates`), or `≥ t` collusion (`threshold_collusion_wall`, `threshold_collusion_destroys_aps_cooperation`) collapse soundness, binding, and cooperative PPE.
- **Finite-prefix audit boundary (Firewall 1):** Passing cryptographic or advantage checks across any finite horizon `0..T` never certifies eternal security (`finite_crypto_audit_prefix_cannot_certify_eternal_security`).
- **Normative boundary (Firewall 2):** Cryptographic verifiability (`CryptoVerifiedSpec`) is strictly `ParamIndep` and never entails normative worth (`crypto_verifiability_not_entails_normative_worth`): an extractive policy can be verified in zero knowledge under `(t, n)` threshold control just as faithfully as a life-preserving one.

## Verification

```bash
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_crypto_closure.py
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_crypto_closure.py --check-only
```
