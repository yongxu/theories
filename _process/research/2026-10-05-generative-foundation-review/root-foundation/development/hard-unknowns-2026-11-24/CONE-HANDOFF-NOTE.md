# Hard Unknowns Wave 2 Receipt: Causal Cone Downstream & Option-Value Coarsening / Handoff Protocols

**Author:** AI-written (Hard Unknowns Wave 2, 25 November 2026), following pre-Lean adversarial referee critiques ([paper attack](CONE-HANDOFF-PAPER-ATTACK.md) and [critique log](CONE-HANDOFF-CRITIQUE-LOG.md)) and `AGENTS.md` Rules 1–7.  
**Branch / Base:** Local branch `hard-unknowns-cone-handoff` cut from `main` (`98e0ce989`) in `/Users/ren/theories/.claude/worktrees/integrator-main`. Zero overlap with `main` (`98e0ce989`), `Becoming.lean`, `_process/BECOMING-WORKBOARD.md`, sibling worktrees, or preserved branch `hard-unknowns-pillar-a` (`2ec6b1120`). Nothing pushed.

---

## 1. Epistemic Classification (`AGENTS.md` Rules 1 & 2)

| Layer | Claim Status | Basis |
|---|---|---|
| Discrete causal-cone projection invariance, `K + 1 ≤ 2 * h` vs `≤ h` latency dichotomy, `ExactCausalAbs` / `.Lifts` + eternal `FiberViabilitySplit`, `ScopeDynamics` commons join, 3 distinct return mechanisms (`RoleUncertainGame`, `MediatedGatePlant`, `OpenWitnessPlant`), and `Clearing.center_not_derived` firewall | **Proved in Lean 4** (0 axioms: 0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `funext`, 0 `.injEq`, 0 `sorry`) | [CausalConeDownstream.lean](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalConeDownstream.lean) (promoted to core from Wave 2 scratch; Wave 2 receipt: 1,533 lines, 112 decls, 61 thms) |
| Cell-clipped `optVal` & `HeldForReading` join, `min(A, C)` loss formula, all-threshold ratio invariance (`k = P₁ + P₂, D = T₁ + T₂`), `(0.6, 0.9) ↦ 0.75` witness + aligned Brier gap (`D = 20 → 180`), greedy screening exclusion on XOR + redundant `(A, A)` control + `Viability.Kernel` & `EndogenousDetectionRace` join, constructive arbitrary-decoder `B / M` handoff bound + encoder `FiberViabilitySplit` + tight binning + `B = 30` scalar (`4`-bit vs `5`-bit) and three-way (`≤ 1331` AM-GM vs `5456` cube count + holder-in-the-loop gate) | **Proved in Lean 4** (0 axioms: 0 `propext`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `funext`, 0 `.injEq`, 0 `sorry`) | [HandoffOptionEntry.lean](../../../../../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/HandoffOptionEntry.lean) (promoted to core from Wave 2 scratch; Wave 2 receipt: 2,205 lines, 98 decls, 63 thms) |
| Falsification sensitivity of 5 key theorems + independent `fractions.Fraction` / `31³` / finite-state Moore DFS cross-checks | **Tested** (`6/6` `unittest` pass in `34.015s`) | [test_cone_handoff_tampers.py](../../../../../../experiments/hard-unknowns/test_cone_handoff_tampers.py) |
| Whether an actual sociotechnical deployment obeys a discrete `UpstreamLaw`, well-calibrated table weights, or `SafeHandoff` assumptions | **Empirical Recognition (Outside Lean)** | `AGENTS.md` Rule 2; must be stated and checked per deployment |

---

## 2. Verbatim Build, Axiom Audit, Hygiene & Tamper Receipts

### 2.1 Combined Lean Build & Zero-Axiom Audit (`scratch_build.py`)

Command:
```sh
cd /Users/ren/theories/.claude/worktrees/integrator-main && python3 -B experiments/integrated-correction/general-framework/generative-basis/lean/becoming/scratch_build.py experiments/hard-unknowns/lean-cone-handoff Becoming.CausalConeDownstream Becoming.HandoffOptionEntry
```

Output (exit code `0`):
```json
{
  "tree": "/Users/ren/theories/.claude/worktrees/integrator-main/experiments/hard-unknowns/lean-cone-handoff",
  "modules": 246,
  "ran": [],
  "reused": 248,
  "unclean": [],
  "audits": {
    "Becoming.CausalConeDownstream": {
      "theorems": 61,
      "declarations": 112,
      "with_axioms": {}
    },
    "Becoming.HandoffOptionEntry": {
      "theorems": 63,
      "declarations": 98,
      "with_axioms": {}
    }
  },
  "seconds": {}
}
```
(Individual `HandoffOptionEntry` compilation + audit after final edit: `"Becoming.HandoffOptionEntry": 5.246s`, `"BecomingHandoffOptionEntryAxiomAudit": 0.797s`, exit `0`, `"with_axioms": {}`.)

### 2.2 Hygiene & `MARKET_WORDS` Audit

Regex scan over non-comment source and all top-level declaration names in both modules returned `HYGIENE_OK`:
- `CausalConeDownstream.lean`: `112` declarations, `0` `MARKET_WORDS` hits, `0` matches for `sorry`, `axiom`, `private`, `lemma`, `class`, `native_decide`, `funext`, or unnamed `instance`.
- `HandoffOptionEntry.lean`: `98` declarations, `0` `MARKET_WORDS` hits, `0` matches for `sorry`, `axiom`, `private`, `lemma`, `class`, `native_decide`, `funext`, or unnamed `instance`.

### 2.3 Negative Semantic Tamper & Independent Python Suite

Command:
```sh
cd /Users/ren/theories/.claude/worktrees/integrator-main && PYTHONDONTWRITEBYTECODE=1 python3 -m unittest discover -s experiments/hard-unknowns -p 'test_cone_handoff_tampers.py' -v
```

Output (`Ran 6 tests in 34.015s` → `OK`):
- `test_independent_combinatorial_and_rational_checks` — `ok` (`(0.6, 0.9) ↦ 0.75` rational check `0` at `1/2`, `3/40` at `3/4`, `9/800` / `2 * sum = 180` at `D = 20`; XOR `0` singletons, `2 * min(k, D-k)` / `1/8` joint, `0` redundant `(A, A)`; `B = 30` exhaustive `31³` `5456` safe triples & `1331` max static product, `4`-bit loss `1` vs `5`-bit `0`; exhaustive Moore-controller blind-prefix DFS for `h ∈ {0..2}`, `K ∈ {0..5}` confirming survival iff `K + 1 ≤ 2 * h`).
- `test_tamper_1_cone_exceed_latency_bound` — `ok` (weakening `K + 1 ≤ 2 * h` to `K ≤ 2 * h` in `delayed_latency_viable_of_le_two_h` rejected by Lean).
- `test_tamper_2_cone_drop_buffered_headroom` — `ok` (dropping initial headroom `d₀ = 2` to `d₀ = 1` in `mediated_gate_obs_learner_saves_both` rejected by Lean).
- `test_tamper_3_cone_inject_sorry_caught_by_audit` — `ok` (`sorry` injection caught).
- `test_tamper_4_handoff_false_zero_loss_at_shifted_cost` — `ok` (claiming `0` value instead of `6` at `3/4` threshold in `zeta_8_3_witness` rejected by Lean).
- `test_tamper_5_handoff_false_static_quota_bound` — `ok` (tightening `static_quota_triples_le_1331` from `1331` to `1330` rejected by Lean).

---

## 3. Headline Theorem Inventory

### 3.1 `Becoming.CausalConeDownstream` (61 theorems)
1. **Universal Cone Projection & Open-Loop Reduction (`08-METHOD.md` §12 item 12):**
   - `universal_causal_cone_invariance` (with exact round-trip bridge `embedUnguided_roundTrip`, `extractUnguided_roundTrip`, `strainWorld_upOrbit_eq_closedOrbit`, `coneOrbit_proj_eq_upOrbit`, `strainWorld_coneOrbit_eq_closedOrbit` to `Becoming.EndogenousEmergence`).
   - `cone_joint_viable_iff_openLoop`, `coneOrbit_u_eq_openUpOrbit`, `coneOrbit_d_eq_openDOrbit`, `coneOrbit_clockMech_d`.
2. **Buffered Downstream & Sharp Latency Dichotomy (`DIRECTION.md` line 57):**
   - `buffered_flip_universal_impossibility` (`buffered_flip_feasible_single` feasibility control).
   - `delayed_latency_impossible_of_gt_two_h`, `delayed_latency_viable_of_le_two_h`, `buffered_latency_iff_le_two_h` (`↔ K + 1 ≤ 2 * h`), and `constant_probe_impossible_of_gt_h` (hedging strictly doubles tolerable latency from `h` to `2 * h`).
3. **`CausalAbstraction` + Eternal `Viability.Kernel` `OplaxHistory.FiberViabilitySplit`:**
   - `cone_exactCausalAbs`, `cone_exactCausalAbs_lifts`, `cone_eternal_fiberViabilitySplit`, `cone_refutes_macro_joint_viability`, `cone_fiberSplit_concrete_witness`.
4. **`ScopeDynamics` Downstream Coupling & Clamped Non-Monotonic Control:**
   - `commons_downstream_coupling`, `uncoordCommonsWitness_downstream_collapses`, `horizon_yield_reversal`.
5. **Three Return Mechanisms & Metaethical Firewall:**
   - Mechanism 1 (`RoleUncertainGame`): `role_uncertain_iff_both`, `role_uniform_policy_exists`, `role_exploit_fails_other`, `role_revealed_exploits_with_higher_yield`.
   - Mechanism 2 (`MediatedGatePlant` + `ReciprocalStabilityWitness`): `mediated_gate_upstream_forces_downstream`, `mediated_gate_obs_learner_saves_both`, `mediated_gate_captured_reduces_to_cone`, `mediated_gate_joins_reciprocal_stability`.
   - Mechanism 3 (`OpenWitnessPlant`): `witness_streams_identical`, `witness_port_care_saves_both`, `witness_indiff_collapses_both`, `witness_port_indiff_separation`, `witness_port_silenced_reduces_to_cone`.
   - Firewall: `causal_cone_metaethical_firewall` (joining `ScopeDynamics.scopeLaw_cannot_entail_unrestricted` and `Clearing.center_not_derived`).

### 3.2 `Becoming.HandoffOptionEntry` (63 theorems)
1. **Option-Value Coarsening Loss, `HeldForReading` Join, & Brier Variance Gap (`ZETA` §8.3):**
   - `coarse_cell_loss_eq_natMin`, `handoff_joins_heldForReading`, `coarse_graining_optionValue_le`, `fixed_threshold_zero_loss_iff`.
   - `optionValue_eq_all_thresholds_iff_const_ratio` (constructive separating ratio `k = P₁ + P₂, D = T₁ + T₂`).
   - `two_mul_sum_upto_sub`, `aligned_grid_brier_gap_identity`, `zeta_8_3_witness`.
2. **Complementary Newcomer Entry vs. Greedy Marginal Screening:**
   - `greedy_marginal_screen_zero_gain_of_cond_ratio`.
   - `xor_complementary_pair_and_redundant_control` (`0` singleton gain for `A` and `B`, `2 * natMin k (D - k)` joint gain, `2` sum at `D = 2`, `0` gain for redundant `(A, A)`).
   - `xor_viable_kernel`, `xor_operational_deadline_separation` (two-phase deadline separation joined to `EndogenousDetectionRace.split_marginal_impossibility` and `split_exchange_turns`).
3. **Constructive `B / M` Handoff Bound, Tightness, & `B = 30` Protocols (`ZETA` §8.2):**
   - `handoff_spaced_collision`, `handoff_safety_or_loss_constructive` (arbitrary nonmonotone decoder via `Becoming.revisits_within`), `handoff_safe_implies_loss_ge_div`, `ceil_div_sub_one_eq_div`.
   - `handoff_encoder_fiberViabilitySplit` (invoking `OplaxHistory.fiberSplit_refutes_macro_viability_soundness`).
   - `handoff_loss_tight`, `scalar_30_4bit_vs_5bit` (`4`-bit drops `1`, `5`-bit loses `0`).
   - `cubic_one_var_le_5324`, `static_quota_triples_le_1331`, `total_triple_prod`, `maxTrueBelow_spec`, `independent_menus_triples_le_1331`.
   - `safe_triples_count_30_eq_5456` (equivalence of full `31³` cube indicator sum and fast triangle counter, evaluating to `5456` at `B = 30`) and `post_proposal_revocable_gate_retains_all`.

---

## 4. Integration Status

This branch carries isolated new files only under `experiments/hard-unknowns/` and `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/hard-unknowns-2026-11-24/`. Wiring into `Becoming.lean`, running `tools/research/lean_catalogue.py` / `research.py render`, and claiming on `_process/BECOMING-WORKBOARD.md` are intentionally deferred to coordinated landing onto `main`.
