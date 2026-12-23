# Pre-Registration Protocol: `signal-channel-emergence-v1`

- **Provenance**: `author-built-synthetic`
- **Epistemic boundaries**:
  - `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`): passing finite synthetic seeds never certifies biological, evolutionary, or silicon reality outside the modeled assumptions.
  - `NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS` (`独 ⊭`): optimizing a synthetic fitness function or `on_time_bits_per_joule` does not entail which goals, stakeholders, or trade-offs should count.
- **Branch base**: `main` at `8178c35bf459e5c4290abc46737fcad1bbb22b0c`.
- **Audited simulation commit cherry-picked**: `63b5fa0f3b` (on top of `e77ae36b19`), preserved **byte-for-byte unchanged** inside `empirical/synthetic/signal-channel-emergence-v1/{sim_emergence.py,sim_noc_routing.py,test_signal_emergence.py}`.
- **Scope**: single-shot held-out synthetic evaluation of:
  1. **Stage A** (`sim_emergence.py`): profit vs. reachability (`2βVar > 1`, `c₀` valley barrier, `N_e · s_scale · c₀`, neutral prior-split duplication saddle for all `K ≥ 1`, matched-elitism shuffled-fitness null).
  2. **Stage B** (`sim_emergence.py`): 7 dimensionless ecological regimes with fixed universal tariffs, balanced communication-necessary cues (chance `0.50`), physical sensor-cell modulator diffusion (zero `hidden_label` oracle), receptor affinity on both broadcasts and wires, plus all **11 mandatory controls**.
  3. **NoC routing** (`sim_noc_routing.py`): 5 arms (`bus`, `tdm`, `fdm`, `noc_mesh`, `noc_ctrl`), 7 reversal regimes (including `mesh_wins_high_load` and `global_broadcast`), shared repeater path accounting, sequential per-message dark-silicon budget admission, held-out `fdm` `k_ch` calibration, strict `<` `CutAt` boundary, `transport_metrics` vs. `delivery_metrics` separation (note: P1-12 intentionally relabeled the earlier `functional_metrics` dict to `delivery_metrics` because on-time bits remain delivery metrics, not downstream receiver-decision accuracy), and exploratory factorial `compare_winner_predictors`.

## Held-Out Seed Schedule (Disjoint from Dev Test Seeds)

| Component | Dev Test Seeds (Excluded) | Pre-Registered Held-Out Seeds |
| --- | --- | --- |
| Stage A sweep (`stage_a_sweep`) | `400`, `1000` | `base_seed = 71000` (`n_e ∈ {16, 60, 180}`, `c0 ∈ {0.005, 0.03, 0.08}`, `n_replicates = 5`, `n_generations = 140`, `beta = 4.0`, `s_scale = 2.0`) |
| Stage B 7 regimes (`evolve_stage_b`) | `0..9`, `200` | `base_seed = 72000` (`3` replicates per regime, stride `101` per regime, `1009` per replicate; `pop_size = 32`, `n_generations = 60`) |
| Stage B controls | `5`, `8`, `9`, `11..21` | `seed_base = 72500` (distinct seed per control `72501..72512`) |
| NoC held-out FDM calibration | `11`, `12` | `cal_seed = 74001`, `eval_seed = 74002` |
| NoC `compare_winner_predictors` | `42` | `seed = 73000` |

## Falsifiable Hypotheses (Frozen Before Single-Shot Execution)

Every hypothesis is evaluated **verbatim** once after `FREEZE-SPEC.json` is committed. Any failure is recorded as `DEFEAT` / `FAIL` without retroactive edits to scripts, thresholds, or `FREEZE-SPEC.json`.

### Stage A — Profit vs. Reachability (`SA-H1..SA-H4`)

- **`SA-H1` (Split threshold & `c0` valley barrier)**:
  - At `beta_crit = 0.5 / var` (`2 * beta * var == 1.0`), `exact_split_delta_loss(..., eps, c0=0.0) > 0` for all `eps ∈ {0.01, 0.05, 0.1, 0.3}`.
  - At `beta = 4.0` (`2 * beta * var > 1`), `exact_split_delta_loss(..., 0.02, c0=0.05) > 0` (small split blocked by overhead) while `exact_split_delta_loss(..., 0.50, c0=0.05) < 0` (large split profitable).
- **`SA-H2` (Neutral duplication saddle for any `K ≥ 1`)**:
  - For unequal parent genomes with `K ∈ {1, 2, 3}` and unequal prior weights, `_duplicate_channel(parent, idx, jitter=0.0)` gives `|loss(dup) - loss(parent) - c0| < 1e-12`.
- **`SA-H3` (Loss-gated emergence defeats shuffled-fitness null)**:
  - At `n_e = 180, c0 = 0.005` (`deterministically_profitable == True`), `delta_emergence_vs_null > 0`.
  - Across **all 9** `(n_e, c0)` cells, the matched-elitism `shuffled_null` has `emergence_rate == 0.0`.
- **`SA-H4` (Profit-vs-reachability separation via `ne_s_c0`)**:
  - At profitable `c0 = 0.005`, `n_e = 180` achieves strictly higher `emergence_rate` than `n_e = 16` (finite-population reachability / mutation supply separation at fixed payoff).
  - At unprofitable `c0 = 0.08` (`deterministically_profitable == False`), `emergence_rate == 0.0` at every `n_e ∈ {16, 60, 180}`.

### Stage B — Ecological Regimes & All 11 Controls (`SB-H1..SB-H4`)

- **`SB-H1` (`bias_only` exact chance `0.50` across all 7 regimes)**:
  - A silent genome with alternating `cell_bias = ±1.5` scores `|task_score - 0.5| < 1e-6` and `hit_rate == 0.0` in every one of the 7 regimes.
- **`SB-H2` (Hidden-context invariance & physical modulator delay)**:
  - Changing only `hidden_label` (`0 → 99`) at constant `env_mod_cue` yields an identical evaluation dictionary.
  - Shortening `mod_deadline` to `0.01` blocks physical modulator diffusion (`task_score_fast > 0.8` vs. `task_score_slow < 0.2`).
- **`SB-H3` (Endogenous ecological separation across regimes, mean of 3 held-out replicates)**:
  - `large_motile_animal`: `mean_n_wires >= 1.0` and `mean_task_score > 0.65`.
  - `starvation_crash`: `mean_n_wires < large_motile_animal.mean_n_wires` (metabolic downsizing under fixed universal tariffs).
  - `large_sessile_plant`: `mean_n_broadcasts >= mean_n_wires`.
  - `unicellular_micro`: `mean_n_wires == 0.0` (since `tau0 == m_deadline`, strict `<` excludes wires).
  - *(All 7 regimes — including `small_paracrine`, `nonstationary_motile`, and `high_lesion` — are reported verbatim with full replicate stats and post-hoc labels.)*
- **`SB-H4` (All 11 controls behave as falsifiers)**:
  1. `control_no_comm` (canonical wired ref in `large_motile_animal`): `task_score_drop > 0.25`.
  2. `control_constant_broadcast` (`large_motile_animal`, `dose=1.0`): `|task_score - 0.5| < 1e-6`.
  3. `control_fixed_decoder` (`large_motile_animal`): `best_metrics.fitness < mean_unrestricted_animal_fitness` (freezing receptors/decoder hurts evolved performance).
  4. `control_randomized_timing` (canonical wired ref in `large_motile_animal`, `n_samples=16`): `task_score_drop > 0.15` and `mean_jittered_hit_rate < original.hit_rate`.
  5. `control_rewired_axons` (canonical wired ref in `large_motile_animal`): `endpoints_changed == True` and `task_score_drop > 0.30`.
  6. `control_equal_energy_broadcast` (canonical wired ref in `large_motile_animal`): `|budget_residual| < 1e-9` and `original.task_score > equal_energy_broadcast.task_score`.
  7. `control_shuffled_fitness` (`large_motile_animal`): `final_pop_mean_fitness < mean_unrestricted_animal_pop_fitness`.
  8. `control_uniform_demand` (from `large_motile_animal`): uniform broadcast probe incurs `crosstalk_load == 0.0` (evolved run also reported verbatim).
  9. `control_slow_actuator` (from `large_motile_animal`): `hit_rate == 0.0` and `|task_score - 0.5| < 0.05`.
  10. `control_runaway_excitation` (canonical wired ref in `large_motile_animal`, `gain_multiplier=8.0`): `energy_spike > 5.0` and `fitness_drop > 0.40`.
  11. `control_modulator_capture` (canonical modulated ref in `nonstationary_motile`, `spoof_strength=1.0`): `task_score_drop > 0.25`.

### NoC Routing Benchmark (`NC-H1..NC-H5`)

- **`NC-H1` (All 7 reversal regimes across all 5 arms: `bus`, `tdm`, `fdm`, `noc_mesh`, `noc_ctrl`)**:
  - `small_n_short_wire`: `bus` strictly beats `noc_mesh` on both `mean_latency` and `on_time_bits_per_joule`.
  - `global_broadcast`: `bus` beats `noc_mesh` by `> 5×` on `on_time_bits_per_joule` and `bus.deadline_hit_rate >= fdm.deadline_hit_rate`.
  - `sparse_starvation`: `tdm` strictly beats both `noc_mesh` and `fdm` on `on_time_bits_per_joule`.
  - `mesh_wins_high_load`: `noc_mesh` strictly beats `bus` and `tdm` on `deadline_hit_rate`, and strictly beats `fdm` on `on_time_bits_per_joule`.
  - `high_rent_congestion`: `inflation_factor > 1.5` and tight `v_max` strictly lowers `noc_mesh.deadline_hit_rate` vs. `v_max = inf`.
  - `cheating_physics_null`: `e_static == 0`, `e_tap == 0`, and `inflation_factor == 1.0` across all 5 arms.
  - `nonstationary_reconfig`: `noc_ctrl` strictly beats `noc_mesh` on both `reconfig_latency` and `reconfig_energy`.
- **`NC-H2` (Energy ledger conservation, `transport_metrics`/`delivery_metrics` separation, and dark-silicon admission)**:
  - Every arm in every reversal regime exposes separate `transport_metrics` and `delivery_metrics` dicts and satisfies `e_wire + e_tap + e_router + e_serdes + e_filter + e_static == e_total` (relative tolerance `1e-12`).
  - Single unaffordable message probe (`e_budget = 1e-13`, `p_static_scale = 0.0`): `on_time_bits == 0`, `throttled_dark_silicon_frac == 1.0`, and `e_total <= e_budget + 1e-24` on `bus`, `tdm`, and `noc_mesh`.
- **`NC-H3` (Strict `<` `CutAt` boundary & TDM non-overlap)**:
  - Bus arrival triple `(t_arr + eps, t_arr, t_arr - eps)` yields `(64, 0, 0)` on-time bits.
  - Two simultaneous TDM messages satisfy `mean_latency_pair >= mean_latency_single + 0.5 * slot_dur - 1e-15`.
- **`NC-H4` (Held-out `fdm` `k_ch` calibration & interior optimum)**:
  - Held-out `cal_seed = 74001`, `eval_seed = 74002` (`p_ch_static = 5e-5, p_tx = 5e-3, w_ch = 1e9, eps_xtalk = 0.02`): `fdm_k_source == "calibrated_held_out"` and `1 < optimal_k_ch < 16`.
- **`NC-H5` (Exploratory factorial winner predictor comparison)**:
  - `compare_winner_predictors(seed=73000)` produces `n_samples == 18` and tests whether `acc_joint_entropy_deadline > acc_majority_baseline` and `acc_joint_entropy_deadline >= acc_node_count_only`. (If violated, report `DEFEAT` verbatim and refrain from claiming superiority over simpler predictors.)

## Freeze & Execution Rule

1. `freeze.py write` generates `FREEZE-SPEC.json` locking SHA-256 hashes of `PROTOCOL.md`, `freeze.py`, `run_all.py`, `sim_emergence.py`, `sim_noc_routing.py`, and `test_signal_emergence.py`.
2. This protocol, freezer, runner, and `FREEZE-SPEC.json` are committed **before** `run_all.py` runs.
3. `run_all.py` verifies `FREEZE-SPEC.json` before running, refuses to overwrite an existing `RESULTS.json`, and executes **exactly once**.
