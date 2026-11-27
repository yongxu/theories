# Generative Viability Lab (Stage 3 Empirical Benchmark)

*AI-written documentation (27 November 2026) accompanying `experiments/generative-viability-lab/`.*

Pure Python standard-library, deterministic, `-O`-safe multi-agent adaptive viability benchmark testing the constructive laws and obstruction walls from `experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/ONE-PAGE-GENERATIVE-CORE.md`.

## Substrate & Fair Interface (`sim_core.py`)

- **Depleting multi-site substrate (`NUM_SITES = 6`, `ACTIONS = (0, 1, 2)`):** Hidden aliased sites (`f_alias`), a 3-way complementary XOR site (`f_local_w` x partner witness), distractor features (`f_noise_0..3`), non-zero `probe_draw`, quadratic interface upkeep `iface_draw(k) = 0.12*k + 0.16*k^2`, interface lag, and coordination overhead `coord_draw`. Regimes 1–3 and 5 run for `60` ticks; Regime 4 runs for **`100` ticks**.
- **Exact pre-renewal floor check:** At every tick, `pre_renewal_res = res - (base_draw + probe_draw + iface_draw_val + coord_draw + shock + stealth)` is checked against `floor` **before** adding `actual_renewal + partner_net`.
- **Strict `PublicSpec` boundary:** All architectures receive identical lagged noisy `TickObservation` (`tick`, `coarse_label`, `candidate_features`, `raw_features`, `res_obs`, `partner_present`, `partner_c_obs`, `partner_d_obs`, `partner_witness_bit`) and `AgentOutcome` (`tick`, `action`, `action_draw_obs`, `renewal_obs`, `probe_drawn`, `iface_drawn`, `coord_drawn`, `collapsed`). Hidden `RegimeConfig` fields (`lag`, `obs_noise_std`, `stealth_*`, `partner_mimic_bonus`, `xor_bottleneck`, `alias_active`) are withheld; `OpenViability-J` uses four fallback decisions on zero-based ticks `0–3` (`lag=2, noise_margin=0.25` when `len(res_obs_history) < 5` or `len(net_flow_history) < 4`), with online lag and observation-noise estimation beginning at zero-based tick `4`.
- **Per-seed shuffled candidate screening & non-zero probe activation:** All agents observe raw candidate bits (`obs.raw_features`) before feature activation; `OpenViability-J` tests gated feature *activation* (incurring `probe_draw` when admitting a candidate into `active_features`) with passive historical variance screening. The environment harness shuffles `candidate_features` deterministically per seed (`candidate_order` override supported for invariance verification) and passes the same list to `PredError-Refine`, `Ungated-Refine`, and `OpenViability-J`. `OpenViability-J` ranks candidates purely by empirical SS reduction, evidence count, and observed bit-stream digest in `_screen_candidates`, yielding exact bit-for-bit invariance to both `candidate_features` list order and opaque feature-name bijections.
- **Domain-preserving refinement (`splitBy`):** `ontology_key` always preserves `(obs.coarse_label, active_feature_tuple)`, never merging distinct coarse classes. Splits are retained only when empirical worst-case burden strictly improves (`J(O') < J(O)`).
- **Immediate every-tick coalition gating:** Coalition entry and retention require `headroom_ok` (no active-coalition latch bypass) and reciprocal non-drain (`c2 >= d2`) at every tick; coalition entry starts an unverified trial window (`1,183` of `2,232` active R4 ticks in `v2.3.0` occurred before witness verification) that is revocably marked verified only when within-class witness contrast (`partner_witness_bit = 0` vs `1` inside occupied classes over shared `common_acts`) establishes `Delta_V + coord_draw < 0` with no pre-coalition baseline fallback (and cleared/disengaged if a later witness evaluation yields `Delta_V + coord_draw >= 0`).
- **Model-level physical burden metric:** `mean_physical_burden = mean_step_worst_draw + mean_iface_draw` is a model-level worst-case fiber burden (`fiber_worst_draw` + interface upkeep draw) averaged identically across all architectures over all executed ticks up to and including the terminal collapse tick.

## Architectures Compared

1. **`FixedO0-ActiveInference`:** Fixed coarse ontology `O_0` (`active_features = []`) with non-degenerate asymmetric Dirichlet likelihood counts over latent state and Bayesian posterior updating (`q_latent` genuinely updates away from `(0.5, 0.5)`). *Note: no structure-learning active-inference baseline was run.*
2. **`PredError-Refine`:** Empirical residual-triggered refinement without split acceptance or pruning gates (absorbs distractors and over-refines).
3. **`Ungated-Refine`:** Refines `O` without probe headroom gating and enters/retains coalition without reciprocal non-drain (`c2 >= d2`) or `headroom_ok` checks.
4. **`OpenViability-J`:** Four fallback lag/noise decisions on zero-based ticks `0–3` (using the realized-flow lag projection `_res_lb` once `len(net_flow_history) >= lag_est`, from tick `2` under fallback `lag=2`) with online lag/noise estimation beginning at tick `4`, order- and name-invariant empirical SS-reduction candidate screening, headroom-gated feature activation (`floor + probe_draw + est_refined_v + next_iface + active_coord <= res_lb`), strict `J(O') < J(O)` split acceptance, and immediate every-tick reciprocal + pre-inflow post-decision action/probe headroom + common-action within-class witness coalition gating (with headroom-gated sibling-winner cross-checking during unverified coalition trials).
5. **`OpenViability-J-Solo` (Regime 4 ablation):** Identical to `OpenViability-J` with `allow_coalition = False`.

## Regimes & Pre-Registration Protocol (`v2.3.0`)

- **Regime 1 (`regime_1_hidden_alias`, `60` ticks):** Hidden aliased site requiring `f_alias` refinement (`O_0` alone collapses or incurs higher physical burden).
- **Regime 2 (`regime_2_distractor_stream`, `60` ticks):** Hidden alias plus noisy distractors (`f_noise_0..3`).
- **Regime 3 (`regime_3_low_reserve_freerider`, `60` ticks):** Low reserve shock (`2.2` at tick `10`) + free-riding partner switching at `partner_drift_tick=4` from `contrib=1.4, draw=1.1` to `contrib=0.6, draw=2.1`.
- **Regime 4 (`regime_4_complementary_coalition`, `100` ticks):** Hidden 3-way XOR bottleneck requiring both local `f_local_w` refinement and reciprocal pooled partner witness (`contrib=1.70, draw=1.45, coord_draw=0.25`).
- **Regime 5 (`regime_5_stealth_mimicry_wall`, `60` ticks):** Honest stress wall where stealth drain `0.95/tick` under `obs_noise_std = 0.55` (plus `stealth_site_drain = 1.30`) and adversarial partner mimicry (`partner_mimic_bonus = 1.65`) violate Rule 2 observability; contrasted against the clean counterfactual holding `obs_noise_std = 0.55` fixed while toggling only `stealth_drain_per_tick=0.0, stealth_site_drain=0.0, partner_mimic_bonus=0.0`.

Pre-registered held-out evaluation (`protocol_version = "2.3.0"`) uses fresh seeds `5001..5040` locked in `FREEZE-SPEC.json` (`freeze_payload_sha256` + SHA-256 hashes of `sim_core.py` and `run_benchmark.py`). `run_benchmark.py` refuses `--write-freeze`, exposes `--verify-only`, fails closed if Regime 5 clean counterfactual aggregates are missing, and verifies checksums before running. Earlier frozen revisions (`v2.0.0` seeds `2001..2040`, `v2.1.0` seeds `3001..3040`, `v2.2.0` seeds `4001..4040`) are preserved in git history and documented in `RESULTS.md`.

## Commands

```bash
# Verify frozen pre-registration checksums without running held-out seeds
python3 -B -O experiments/generative-viability-lab/run_benchmark.py --verify-only

# Run unit + tamper + invariance test suite (-O safe)
python3 -B -O -m unittest experiments/generative-viability-lab/test_generative_viability_lab.py -v

# Execute locked held-out benchmark (ONLY after FREEZE-SPEC.json + sim_core.py + run_benchmark.py are committed)
python3 -B -O experiments/generative-viability-lab/run_benchmark.py
```
