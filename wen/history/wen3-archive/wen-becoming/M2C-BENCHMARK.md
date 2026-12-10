# Milestone M2c Benchmark Report (`限计.wen`, `限计下.wen`, `独界上.wen`, `独界下.wen`)

## Status & Verification Scope

- **Full BO10 Live-Lean + Dual-Kernel Verified (`verify_m2c.py` PASS)**: All 4 `.wen` modules (`100%` of `FiniteCounting.lean` `43/43` and `100%` of `EvaluativeIndependence.lean` `93/93`) pass `daoli_elab_wasm` elaboration with `goal_origin === "daoli-goal"`, `DCERT\x01` certification, dual-kernel `op 1` & byte-identical `op 2` cross-verification (frozen `daoli_kernel_wasm.wasm` AND self-hosted `wen-kernel.wasm` compiled from `daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm` with `0` imports and `WebAssembly.validate === true`), deterministic Lean 4 export matching (`WenExport/*Export.lean`), pure `Init`-only static non-vacuity/zero-axiom audits (`bad_refs = 0`), AND live `Lean 4.30.0-rc2` (`lean -DwarningAsError=true`, `0` axioms, `0` `sorry`, `408` `#print axioms` checks) across all 4 equivalence files (`WenEquivalence/{FiniteCountingEquiv,FiniteCountingLowerEquiv,EvaluativeIndependenceEquiv,EvaluativeIndependenceLowerEquiv}.lean`, `136/136` `↔` bridges) via `verify_m2c.py`.

## Dual-Kernel Pipeline & Integrity Receipts

- Frozen `daoli_kernel_wasm.wasm` (`178,251 B`): SHA-256 `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`.
- Self-hosted `wen-kernel.wasm` (`194,449 B`, `0` imports, `WebAssembly.validate=true`): SHA-256 `7a785413e29753c8820d77307f8a962cdccb5aed4e8e9593578c947d9e2b1fa4`.

| Artifact | Origin | `DCERT\x01` | `goal_dcert` | Dual-Kernel `op 1` (`S1`) MATCH & SHA-256 | Dual-Kernel `op 2` Export |
| --- | --- | ---: | ---: | --- | ---: |
| `限计.wen` (`FiniteCounting` Sec 1–3) | `daoli-goal` | `353,645 B` | `19,096 B` | `root_id=200`, `63,364` steps / `15,920,286 B` arena (`6c6069c4...36e9f`) | `266,069 B` (`115` thms) |
| `限计下.wen` (`FiniteCounting` Sec 4) | `daoli-goal` | `325,913 B` | `14,290 B` | `root_id=205`, `63,277` steps / `16,219,339 B` arena (`3995eef7...c70`) | `232,496 B` (`132` thms) |
| `独界上.wen` (`EvaluativeIndependence` Sec 1–2C) | `daoli-goal` | `311,261 B` | `25,640 B` | `root_id=254`, `60,134` steps / `16,664,402 B` arena (`e56edfee...818a`) | `261,764 B` (`131` thms) |
| `独界下.wen` (`EvaluativeIndependence` Sec 3–4) | `daoli-goal` | `246,164 B` | `26,959 B` | `root_id=190`, `52,022` steps / `16,556,143 B` arena (`00a81903...dcb05`) | `220,691 B` (`74` thms) |

## Honest Compression & Coverage Metrics

| Module / Slice | Reproduced Theorems | Total LOC (Lean → Wen) | Code LOC (Lean → Wen) | Total UTF-8 Bytes (Lean → Wen) | Code UTF-8 Bytes (Lean → Wen) | Total Tokens (Lean → Wen) | Code Tokens (Lean → Wen) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `限计.wen` (`FiniteCounting` Sec 1–3) | `33 / 43` | `919 → 730` (**1.26x**) | `726 → 637` (**1.14x**) | `48,056 → 52,908` (`0.91x`) | `39,074 → 51,681` (`0.76x`) | `12,511 → 18,736` (`0.67x`) | `10,327 → 18,554` (`0.56x`) |
| `限计下.wen` (`FiniteCounting` Sec 4) | `10 / 43` | `919 → 789` (**1.16x**) | `726 → 704` (**1.03x**) | `48,056 → 58,001` (`0.83x`) | `39,074 → 57,416` (`0.68x`) | `12,511 → 19,776` (`0.63x`) | `10,327 → 19,664` (`0.53x`) |
| **`FiniteCounting` Combined** | **43 / 43 (100%)** | `919 → 1,519` (`0.61x`) | `726 → 1,341` (`0.54x`) | `48,056 → 110,909` (`0.43x`) | `39,074 → 109,097` (`0.36x`) | `12,511 → 38,512` (`0.32x`) | `10,327 → 38,218` (`0.27x`) |
| `独界上.wen` (`EvaluativeIndependence` Sec 1–2C) | `70 / 93` | `1,551 → 704` (**2.20x**) | `1,098 → 627` (**1.75x**) | `82,247 → 49,897` (**1.65x**) | `58,941 → 49,355` (**1.19x**) | `17,230 → 12,902` (**1.34x**) | `12,289 → 12,780` (`0.96x`) |
| `独界下.wen` (`EvaluativeIndependence` Sec 3–4) | `23 / 93` | `1,551 → 473` (**3.28x**) | `1,098 → 421` (**2.61x**) | `82,247 → 39,024` (**2.11x**) | `58,941 → 38,747` (**1.52x**) | `17,230 → 10,035` (**1.72x**) | `12,289 → 9,973` (**1.23x**) |
| **`EvaluativeIndependence` Combined** | **93 / 93 (100%)** | `1,551 → 1,177` (**1.32x**) | `1,098 → 1,048` (**1.05x**) | `82,247 → 88,921` (`0.92x`) | `58,941 → 88,102` (`0.67x`) | `17,230 → 22,937` (`0.75x`) | `12,289 → 22,753` (`0.54x`) |

### Engineering & Kernel Arena Notes (Reported Without Padding)

1. **`16 MiB` frozen kernel `alloc_bytes` ceiling motivates clean Upper/Lower splits**: The frozen `daoli_kernel_wasm.wasm` enforces a `16 MiB` (`16,777,216 B`) heap allocation limit per `DCERT\x01` bundle. All four slices stay strictly within that ceiling (`15.92 MB`, `16.22 MB`, `16.66 MB`, `16.56 MB`) while together covering `43/43` (`100%`) of `Becoming.Kernel.FiniteCounting` and `93/93` (`100%`) of `Becoming.EvaluativeIndependence`. Note `独界下.wen` promotes `(x:F)` of `ReachesAlong` to a parameter so `ReachesAlong.rec` arity matches Lean `4.30.0-rc2`'s fixed-index promotion while keeping curried types identical (`16,556,143 B` arena).
2. **Self-contained Nat prelude vs Lean `Init` (`div`/`mod`/Bézout/CRT)**: `FiniteCounting.lean` imports `Becoming.Prelude` and `Becoming.CoreHelpers` (plus Lean's built-in `Nat` arithmetic & `omega`/`decide`/`simp` equivalents); reproducing Sec 4 (`限计下.wen`) in zero-axiom μCIC required self-contained inductive `NatPair`, Euclidean division/modulo decomposition, `euclidGcd`, Bézout identity (`bezout_euclidGcd`), Nat-only pigeonhole (`revisits`), and Chinese Remainder hit (`coprime_phase_hit`) with explicit `@eq_trans`/`@congrArg` endpoints to keep arena usage under `16.22 MB`.
3. **Single-namespace `DaoliKernelExport` Equiv split (4 standalone files = `136/136` live `↔` bridges)**: Every `op 2` Lean export declares `namespace DaoliKernelExport` with its own `DBool`, `DNat`, etc., so two `WenExport/*Export.lean` files cannot both be `import`ed into the same Lean file. Accordingly, `FiniteCountingEquiv.lean` bridges the `33` Upper theorems (`Sec 1–3`, `33/33` equivs, `99` `#print axioms`) and `FiniteCountingLowerEquiv.lean` bridges the `10` Lower theorems (`Sec 4`, `10/10` equivs, `30` `#print axioms`); `EvaluativeIndependenceEquiv.lean` bridges the `70` Upper theorems (`Sec 1–2C`, `70/70` equivs, `210` `#print axioms`) and `EvaluativeIndependenceLowerEquiv.lean` bridges the `23` Lower theorems (`Sec 3–4`, `23/23` equivs, `69` `#print axioms`). All 4 `*Equiv.lean` files are audited and compiled by `verify_m2c.py` and `check_wen_equivalence.py`.
4. **Constructive higher-order `↔` bridges without `funext`/`propext`**: For `Recoverable`/`NoReturnAt` (quantifying over `(Nat → C → Nat) → Prop`) and `pairOrder_not_entails_both` (quantifying over `Extra : (TwoOutcomePair → TwoOutcomePair → Prop) → Prop`), existential wrapper predicates (`feasibleOfNat`/`feasibleOfDn`, `ExtraD`/`ExtraB`) preserve exact bidirectional logical equivalence with `0` `funext`, `0` `propext`, and `0` axioms.

## Structural Zero-Axiom `↔` Equivalence Bridges & Theorem Inventory

### `Becoming.Kernel.FiniteCounting` (`43 / 43 = 100%`)

- **Upper (`限计.wen` → `FiniteCountingExport.lean` + `FiniteCountingEquiv.lean`, `33/33` bridged, `bad_refs=0`, `99` `#print axioms`)**:
  - Sec 1 (`9`): `two_ne_odd`, `stock_unheld`, `indexed_stock_unheld`, `no_injective_into_shorter_list`, `distinct_of_distinctUnder`, `eq_of_rel_of_distinctUnder`, `card_lower_bound_of_pairwise_sep`, `upto_length`, `nat_pigeonhole_bounded`.
  - Sec 2 (`15`): `first_of_decided`, `CutAt.iff_lt`, `CutAt.unique`, `cutAt_of_past`, `CutAt.turn_in_time_iff`, `CutAt.late_turn_fails`, `reserve_margin_viable_iff`, `late_margin_breach`, `monotone_drain_antitone`, `monotone_reserve_antitone`, `Recoverable.earlier`, `NoReturnAt.recoverable_iff`, `NoReturnAt.unique`, `NoReturnAt.parts`, `noReturnAt_of_past`.
  - Sec 3 (`9`): `Reach.trans`, `Reach.head_step`, `Reach.last_step`, `exists_pred_chain`, `reach_of_back_chain`, `hasPredecessors_iff_reached_from_cycle`, `exists_cycle_iff_nonempty`, `cycle_has_distinct_predecessor`, `singleton_hasPredecessors_iff`.
- **Lower (`限计下.wen` → `FiniteCountingLowerExport.lean` + `FiniteCountingLowerEquiv.lean`, `10/10` bridged, `bad_refs=0`, `30` `#print axioms`)**:
  - Sec 4 (`10`): `shiftRemoving_of_lt`, `shiftRemoving_of_ge`, `surjective_of_inj_on_lt`, `bezout_euclidGcd`, `bezoutCoprime_of_euclidGcd_one`, `dvd_of_bezoutCoprime_mul`, `mod_mul_add_self`, `diff_eq_mul_of_mod_eq`, `sub_mul_nat`, `coprime_phase_hit` (plus `nat_pigeonhole_bounded` core).

### `Becoming.EvaluativeIndependence` (`93 / 93 = 100%`)

- **Upper (`独界上.wen` → `EvaluativeIndependenceUpperExport.lean` + `EvaluativeIndependenceEquiv.lean`, `70/70` bridged, `bad_refs=0`, `210` `#print axioms`)**:
  - Sec 1 (`19`): `independent_of_dynamics`, `Independent.admits_rival`, `Independent.not_entails`, `Independent.not_entails_dep`, `Independent.cannot_entail`, `Independent.cannot_entail_dep`, `Independent.entails_iff_universal`, `Independent.entails_iff_universal_at_dep`, `Independent.implies_target`, `Independent.not_strictly_weaker`, `Independent.iff_of_weaker`, `independent_necessary_countermodel`, `counterparameter_necessary_countermodel`, `witness_necessary_countermodel`, `rivalPredicate_iff_lacks`, `not_rivalPredicate_iff`, `excludes_rivals_universal_iff`, `all_iff_not_rivalPredicate_of_decidable`, `not_rivalPredicate_implies_all_iff_dne`.
  - Sec 2A (`7`): `windowSum_ge_len_of_positive`, `nat_positive_weight_not_uniformly_window_dominated`, `nat_positive_weight_has_nonempty_nonWindowMyopic`, `windowSum_myopicPositiveWeightOf`, `positive_everywhere_yet_arbitrarily_myopic`, `nonWindowMyopic_not_entails`, `nonMyopic_not_entails`.
  - Sec 2B (`38`): `pairMin_le_left`, `pairMin_le_right`, `le_pairMin`, `pairMax_ge_left`, `pairMax_ge_right`, `pairMax_le`, `pairMin_swap`, `pairMax_swap`, `pairMin_add_pairMax`, `sumBetter_strictOrder`, `floorBetter_strictOrder`, `lexiMinBetter_strictOrder`, `sumBetter_swapInvariant`, `floorBetter_swapInvariant`, `lexiMinBetter_swapInvariant`, `sumBetter_sortedMonotone`, `lexiMinBetter_sortedMonotone`, `componentMonotone_of_sortedMonotone`, `pairOrder_not_entails_both`, `profileMin_add_profileMax`, `utilitarianBetter_strictOrder`, `leximinBetter_strictOrder`, `utilitarianBetter_pareto`, `leximinBetter_pareto`, `leximinBetter_prefers_bothSupported`, `mixed_aggregation_reversal_witness`, `aggregation_rule_not_entails_both`, `bothSupported_preference_not_entails`, `lotteryMin_add_lotteryMax`, `expectedBetter_strictOrder`, `lexiFloorBetter_strictOrder`, `expectedBetter_swapInvariant`, `lexiFloorBetter_swapInvariant`, `expectedBetter_stochasticMonotone`, `lexiFloorBetter_stochasticMonotone`, `lottery_swap_invariant`, `stochastic_risk_attitude_reversal`, `risk_attitude_not_entails_both`.
  - Sec 2C (`6`): `triangle_each_context_has_local_section`, `triangle_any_two_contexts_have_common_section`, `triangle_no_global_section`, `triangle_no_global_classical_assignment`, `specker_contextual_valuations_not_entails`, `context_indexed_not_entails`.
- **Lower (`独界下.wen` → `EvaluativeIndependenceLowerExport.lean` + `EvaluativeIndependenceLowerEquiv.lean`, `23/23` bridged, `bad_refs=0`, `69` `#print axioms`)**:
  - Sec 3 (`14`): `coupled_orbit_invariant_beyond_obs`, `hObs_necessary_countermodel`, `coupled_obs_only_cannot_save_both_worlds`, `value_sensitive_coupled_policy_witness`, `refined_obs_admits_coupled_protector`, `ScopeContinuationModel.narrowContinuation_eq`, `nat_lt_of_add_lt_left`, `nat_eq_of_add_eq_left`, `ScopeContinuationModel.continuation_trichotomy`, `unbacked_support_below_narrow`, `support_pos_necessary_countermodel`, `feedback_support_exceeds_narrow`, `scope_continuation_gap_grows`, `endogenous_revision_lock`.
  - Sec 4 (`9`): `rung0_le_rung1`, `rung1_le_rung2`, `rung2_le_rung3`, `rung2_le_rung4`, `rung4_le_rung5`, `rung3_le_rung5`, `affected_strictly_weaker_yet_counts_every_dependent`, `reaches_ladder_iff`, `scope_ladder_strict_separations`.

## Reproduction

```bash
# Under EXACT_LEAN=0 hold (daoli-elab + daoli-goal + dual-kernel op1/op2 + static audit):
EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2c.py --no-lean

# Post-BO10 full verification (adds lean -DwarningAsError=true + #print axioms):
LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_m2c.py
```
