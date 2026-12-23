# Single-Shot Held-Out Results: `signal-channel-emergence-v1`

> **Read with [ERRATUM.md](ERRATUM.md).** The score below is the runner's: `12/13`, with `NC-H2` defeated. By the protocol's own text `SA-H4` fails and `NC-H2` holds, and eight of the thirteen outcomes were fixed before the freeze. That reading is also `12/13`; counting both as defeats gives `11/13`. Quote the three counts together. The text below is unchanged.

- **Provenance**: `author-built-synthetic`
- **Epistemic boundaries**: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`), `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`)
- **Freeze commit**: `7b2ea59e54d6b210a53fae686801c994b2159995`
- **Freeze spec SHA-256**: `1a9483642c573602a6732edc0dce416cb41814be733b4183d70eb1364edde95d`
- **External empirical validation**: `false`
- **Elapsed**: `190.44s`
- **Hypotheses passed**: **12 / 13**

## Hypothesis Verdict Summary (Verbatim)

| ID | Verdict | Description |
| --- | --- | --- |
| `SA-H1` | **PASS** | 2*beta*Var==1 boundary & c0 valley barrier |
| `SA-H2` | **PASS** | Exact neutral duplication saddle for K=1,2,3 (jitter=0) |
| `SA-H3` | **PASS** | delta_emergence_vs_null > 0 at (180, 0.005) and all 9 shuffled_null rates == 0 |
| `SA-H4` | **PASS** | Reachability separation at c0=0.005 (Ne=180 > Ne=16) and 0 emergence on unprofitable cells |
| `SB-H1` | **PASS** | bias_only silent genome scores exact 0.50 (hit_rate 0) across all 7 regimes |
| `SB-H2` | **PASS** | hidden_label invariance & physical modulator diffusion delay |
| `SB-H3` | **PASS** | Endogenous ecological separation across regimes |
| `SB-H4` | **PASS** | All 11 controls pass falsifier criteria |
| `NC-H1` | **PASS** | All 7 reversal regimes incl. mesh_wins_high_load & global_broadcast |
| `NC-H2` | **DEFEAT** | Exact energy ledger conservation, transport_metrics/delivery_metrics split, dark-silicon admission |
| `NC-H3` | **PASS** | Strict < CutAt boundary & TDM non-overlap |
| `NC-H4` | **PASS** | Held-out FDM k_ch calibration yields interior optimum 1 < K* < 16 |
| `NC-H5` | **PASS** | Joint (entropy, deadline) LOO > majority baseline & >= node_count_only |

## Stage A — Profit vs. Reachability (`base_seed=71000`)

| `N_e` | `c0` | `N_e*s*c0` | Det. Profitable | Sel. Rate | Null Rate | `delta_vs_null` | Mean Loss |
| ---: | ---: | ---: | :---: | ---: | ---: | ---: | ---: |
| 16 | 0.005 | 0.16 | yes | 0.60 | 0.00 | +0.60 | 0.4048 |
| 16 | 0.030 | 0.96 | yes | 0.20 | 0.00 | +0.20 | 0.4666 |
| 16 | 0.080 | 2.56 | yes | 0.00 | 0.00 | +0.00 | 0.4444 |
| 60 | 0.005 | 0.60 | yes | 0.80 | 0.00 | +0.80 | 0.3408 |
| 60 | 0.030 | 3.60 | yes | 0.20 | 0.00 | +0.20 | 0.4351 |
| 60 | 0.080 | 9.60 | yes | 0.00 | 0.00 | +0.00 | 0.4597 |
| 180 | 0.005 | 1.80 | yes | 1.00 | 0.00 | +1.00 | 0.2839 |
| 180 | 0.030 | 10.80 | yes | 0.60 | 0.00 | +0.60 | 0.3849 |
| 180 | 0.080 | 28.80 | yes | 0.40 | 0.00 | +0.40 | 0.4275 |

## Stage B — 7 Ecological Regimes (mean of 3 held-out replicates, `base_seed=72000`)

| Regime | Mean Wires | Mean BCs | Mean Ligands | Mean Mod | Task Score | Hit Rate | Starved | Post-Hoc Labels |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `unicellular_micro` | 0.00 | 3.00 | 1.67 | 0.00 | 0.812 | 0.667 | 0.00 | `diffuse_minimal, paracrine_multimol, diffuse_minimal` |
| `small_paracrine` | 0.67 | 2.67 | 1.00 | 0.00 | 0.694 | 0.444 | 0.00 | `diffuse_minimal, diffuse_minimal, wired_sparse_reuse` |
| `large_sessile_plant` | 0.00 | 3.67 | 1.67 | 0.06 | 0.849 | 1.000 | 0.00 | `diffuse_minimal, diffuse_minimal, paracrine_multimol` |
| `large_motile_animal` | 1.00 | 0.00 | 1.00 | 0.01 | 0.667 | 0.333 | 0.00 | `wired_distinct_ligands, wired_distinct_ligands, wired_distinct_ligands` |
| `nonstationary_motile` | 0.67 | 3.67 | 1.33 | 0.50 | 0.555 | 0.222 | 0.00 | `minimal_baseline, wired_plus_modulator, minimal_baseline` |
| `starvation_crash` | 0.00 | 0.00 | 1.00 | 0.00 | 0.500 | 0.000 | 0.00 | `minimal_baseline, minimal_baseline, minimal_baseline` |
| `high_lesion` | 2.33 | 1.33 | 2.33 | 0.02 | 0.630 | 0.278 | 0.00 | `wired_distinct_ligands, wired_distinct_ligands, redundant_decentralized` |

### Stage B — 11 Mandatory Controls (`SB-H4`)

| Control | Verdict |
| --- | --- |
| `control_no_comm` | **PASS** |
| `control_constant_broadcast` | **PASS** |
| `control_fixed_decoder` | **PASS** |
| `control_randomized_timing` | **PASS** |
| `control_rewired_axons` | **PASS** |
| `control_equal_energy_broadcast` | **PASS** |
| `control_shuffled_fitness` | **PASS** |
| `control_uniform_demand` | **PASS** |
| `control_slow_actuator` | **PASS** |
| `control_runaway_excitation` | **PASS** |
| `control_modulator_capture` | **PASS** |

## NoC Routing — 7 Reversal Regimes (5 Arms)

| Regime | Winner (`pick_winner`) | `NC-H1` Sub-Check |
| --- | --- | --- |
| `small_n_short_wire` | `bus` | **PASS** |
| `global_broadcast` | `fdm` | **PASS** |
| `sparse_starvation` | `tdm` | **PASS** |
| `mesh_wins_high_load` | `noc_mesh` | **PASS** |
| `high_rent_congestion` | `bus` | **PASS** |
| `cheating_physics_null` | `fdm` | **PASS** |
| `nonstationary_reconfig` | `fdm` | **PASS** |

### NoC — Held-Out FDM Calibration & Factorial Predictor Check

- **Held-out FDM `k_ch`**: `2` (`fdm_k_source=calibrated_held_out`, hits `0.062`, bpj `7.827e+10`)
- **Winner predictors (`seed=73000`, `n=18`)**: majority `0.667`, node-count-only `0.000`, joint `(entropy, deadline)` `1.000`
- **Note on `transport_metrics` vs `delivery_metrics`**: P1-12 intentionally renamed `functional_metrics` → `delivery_metrics` because on-time bits measure delivery, not downstream receiver decisions.
