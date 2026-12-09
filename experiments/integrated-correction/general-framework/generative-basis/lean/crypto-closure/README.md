# Cryptography Minimal Necessary Closure (`CryptoClosure` — Row `FPC3`)

**Question.** What minimal cryptographic mechanisms close the bounded-resource adversarial layer for Stratum 2 guardian-free alignment — separating information-theoretic distinguishability (`TV > 0`) from budget-bounded observer blindness, preventing retroactive log/rule rewriting and private-challenge front-running, and enabling guardian-free distributed verification — and where do their impossibility walls and firewalls stand?

## Package Architecture (Zero Standalone `lakefile.toml`, Zero Overlap with `CB4`)

| Module | Layer | Axiom Profile | Main Results & Bridges |
|---|---|---|---|
| [`CryptoClosure/CommitmentAndAntiRewrite.lean`](CryptoClosure/CommitmentAndAntiRewrite.lean) | `L1` (`Init`-only) | **`0` axioms `[]`** | `CommitScheme`, `PerfectBinding`, `PerfectHiding`, `perfect_hiding_and_binding_incompatible` wall, `bindingOnlyCommit_separates` / `xorHidingCommit_separates`, anti-rewrite bridges to `Becoming.SeamLoop` (`sharedFacadePlant`) and `ConstructiveSynthesis.ReflectiveCapture` (`activeSelfBlindingLoop`), anti-frontrunning bridges to `Becoming.PerformativeRecognition.private_challenge_catches_facade_before_collapse`, and `non_hiding_challenge_enables_frontrunning` wall. |
| [`CryptoClosure/PremiseCollapseHeadroom.lean`](CryptoClosure/PremiseCollapseHeadroom.lean) | `L1` (`Init`-only) | **`0` axioms `[]`** | Closure #5: sudden computational-trapdoor collapse vs. `CutAt` migration deadline & `DiscreteDissipative` (`sudden_assumption_collapse_breaches_if_margin_lt_migration`, `preemptive_migration_headroom_preserves_viability`), `BoundedBindingAt` collapse vs. `PerfectBinding` capability-jump immunity (`computational_binding_breaks_under_capability_jump`, `perfect_binding_invariant_under_capability_jump`), and dual firewalls (`finite_unbroken_history_never_certifies_future_hardness` `验 ⊭`, `migration_headroom_dynamics_not_entails_normative` `独 ⊭`). |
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

## Runtime Anchor Audit (`DCERT\x01` & `provenance_sha256` — Read-Only Inspection)

Read-only audit of `tools/non_sovereign_mirror/` (`mirror_core.py`, `mcp_server.py`, `cli.py`) and `daoli/pcgt_bridge.py`:

- **Cryptographic anchor:** Both runtime seals rely on **SHA-256 (`hashlib.sha256`)** rather than number-theoretic trapdoor assumptions (zero RSA, ECC, ECDSA, or Ed25519 signing/encryption primitives; `"id_rsa"` in `mirror_core.py` appears only as a sensitive-path string cue inside `_HARD_POLICY_ACTION_CUES` for `check_action`):
  - `daoli/pcgt_bridge.py` (`pcgt-v1` / `Op 16`) hashes `goal_bytes` with `hashlib.sha256` (`goal_sha256`), pins `FROZEN_KERNEL_WASM_SHA256`, and cross-checks `cert_sha256` (`verified.sha256.hex()`) and `goal_sha256` between `daoli_cgg_wasm.wasm` and `daoli-wasm/referee-py/dcert_referee.py` over `DCERT\x01` binary certificates.
  - `tools/non_sovereign_mirror/mirror_core.py` computes `provenance_sha256` via `hashlib.sha256` over canonical JSON (`sort_keys=True`, `separators=(",", ":")`) for `3阶` `CalibratedEdge [S2]` proposals, keeping empirical feedback strictly outside `S1` / `DCERT\x01` (`outside_dcert=True`, `mutates_s1=False`, `lean_anchors=[]`, enforced by `E_S1_IMMUTABLE`, `E_FW2_BLOCK`, `E_OUTSIDE_DCERT_REQUIRED`, and `NEVER_CERTIFIED_BY_FINITE_LOGS`).
- **What remains an empirical migration boundary (`验 ⊭` & `CutAt`):**
  1. Relying on SHA-256 insulates `DCERT\x01` and `provenance_sha256` against sudden asymmetric trapdoor breaks (e.g., RSA/ECC collapse), **but** SHA-256 collision/second-preimage resistance is itself a finite-output computational assumption (`BoundedBindingAt`), NOT unconditional `PerfectBinding`.
  2. By `finite_unbroken_history_never_certifies_future_hardness` (`验 ⊭`), unbroken SHA-256 history never certifies eternal hardness. Any future hash deprecation or seal-format rotation remains subject to the `CutAt` headroom boundary (`sudden_assumption_collapse_breaches_if_margin_lt_migration` vs. `preemptive_migration_headroom_preserves_viability`): migration must complete preemptively or within `migrateSteps ≤ margin`.

## Verification

```bash
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_crypto_closure.py
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_crypto_closure.py --check-only

# Standalone Init-only Closure #5 (`PremiseCollapseHeadroom`, zero Mathlib, zero lake)
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/check_premise_collapse_headroom.py
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/crypto-closure/test_premise_collapse_headroom_tampers.py -v
```
