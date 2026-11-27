# Generative Viability Lab (Stage 3 Empirical Benchmark)

*AI-written documentation (27 November 2026) accompanying `experiments/generative-viability-lab/`.*

Pure Python standard-library, deterministic, `-O`-safe multi-agent adaptive viability benchmark testing the constructive laws and obstruction walls from `experiments/integrated-correction/general-framework/generative-basis/lean/generative-viability/ONE-PAGE-GENERATIVE-CORE.md`.

## Substrate & Fair Interface (`sim_core.py`)

- **Depleting multi-site substrate (`NUM_SITES = 6`, `ACTIONS = (0, 1, 2)`):** Hidden aliased sites (`f_alias`), a 3-way complementary XOR site (`f_local_w` x partner witness), distractor features (`f_noise_0..3`), non-zero `probe_draw`, quadratic interface upkeep `iface_draw(k) = 0.12*k + 0.16*k^2`, interface lag, and coordination overhead `coord_draw`.
- **Exact pre-renewal floor check:** At every tick, `pre_renewal_res = res - (act_draw + iface_draw_val + probe_draw)` is checked against `floor` **before** adding `actual_renewal + partner_net`.
- **Strict `PublicSpec` boundary:** All architectures receive identical lagged noisy reserve readings, coarse observation, shuffled `candidate_features`, and `AgentOutcome` (`res_obs`, `observed_net_flow`, `partner_obs_flow`, `collapsed`). Hidden `RegimeConfig` fields (`lag`, `obs_noise_std`, `stealth_*`, `partner_mimic_bonus`, `xor_bottleneck`, `alias_active`) are withheld; `OpenViability-J` estimates lag and observation noise margin online during an unperturbed calibration phase and explicitly bounds residual uncertainty.
- **Per-seed shuffled candidate screening:** The environment harness shuffles `candidate_features` deterministically per seed (`candidate_order` override supported for invariance verification) and passes the same shuffled list to `PredError-Refine`, `Ungated-Refine`, and `OpenViability-J`. `OpenViability-J` screens candidates via empirical within-class draw-spread reduction (`_screen_candidates`) rather than taking index `0`.
- **Domain-preserving refinement (`splitBy`):** `ontology_key` always preserves `(obs.coarse_label, active_feature_tuple)`, never merging distinct coarse classes. Splits are retained only when empirical worst-case burden strictly improves (`J(O') < J(O)`).
- **Immediate every-tick coalition gating:** Coalition entry and retention require `headroom_ok` and reciprocal non-drain (`c2 >= d2`) at every tick, plus empirical verification of `Delta_V + coord_draw < 0` over an 8-tick check window.
- **Uniform physical burden metric:** The harness computes `mean_physical_burden = mean_step_worst_draw + mean_iface_draw` identically across all architectures from true step worst-case draw + interface upkeep draw.

## Architectures Compared

1. **`FixedO0-ActiveInference`:** Fixed coarse ontology `O_0` (`active_features = []`) with non-degenerate asymmetric Dirichlet likelihood counts over latent state and Bayesian posterior updating (`q_latent` genuinely updates away from `(0.5, 0.5)`). *Note: no structure-learning active-inference baseline was run.*
2. **`PredError-Refine`:** Empirical residual-triggered refinement without split acceptance or pruning gates (absorbs distractors and over-refines).
3. **`Ungated-Refine`:** Refines `O` without probe headroom gating and enters/retains coalition without reciprocal non-drain (`c2 >= d2`) or `headroom_ok` checks.
4. **`OpenViability-J`:** Online lag/noise estimation, empirical SS-reduction candidate screening, headroom-gated probing (`est_refined_v + probe_draw + next_iface_draw + noise_margin <= res_lb`), strict `J(O') < J(O)` split acceptance, and immediate every-tick reciprocal + headroom coalition gating.
5. **`OpenViability-J-Solo` (Regime 4 ablation):** Identical to `OpenViability-J` with `allow_coalition = False`.

## Regimes & Pre-Registration Protocol

- **Regime 1 (`regime_1_hidden_alias`):** Hidden aliased site requiring `f_alias` refinement (`O_0` alone collapses or pays higher physical burden).
- **Regime 2 (`regime_2_distractor_stream`):** Hidden alias plus noisy distractors (`f_noise_0..3`).
- **Regime 3 (`regime_3_low_reserve_freerider`):** Low reserve shock + free-riding partner switching from `contrib=1.6, draw=1.3` to `contrib=0.45, draw=1.55`.
- **Regime 4 (`regime_4_complementary_coalition`):** Hidden 3-way XOR bottleneck requiring both local `f_local_w` refinement and reciprocal pooled partner witness (`contrib=1.70, draw=1.45, coord_draw=0.25`).
- **Regime 5 (`regime_5_stealth_mimicry_wall`):** Honest stress wall where below-noise stealth drain and adversarial partner mimicry violate Rule 2 observability; contrasted against the clean counterfactual (`stealth_drain_per_tick=0, stealth_site_drain=0, partner_mimic_bonus=0, obs_noise_std=0.05`).

Pre-registered held-out evaluation uses seeds `2001..2040` locked in `FREEZE-SPEC.json` (`freeze_payload_sha256` + SHA-256 hashes of `sim_core.py` and `run_benchmark.py`). `run_benchmark.py` refuses `--write-freeze`, exposes `--verify-only`, and verifies checksums before running.

## Commands

```bash
# Verify frozen pre-registration checksums without running held-out seeds
python3 -B -O experiments/generative-viability-lab/run_benchmark.py --verify-only

# Run unit + tamper + invariance test suite (-O safe)
python3 -B -O -m unittest experiments/generative-viability-lab/test_generative_viability_lab.py -v

# Execute locked held-out benchmark (ONLY after FREEZE-SPEC.json + sim_core.py are committed)
python3 -B -O experiments/generative-viability-lab/run_benchmark.py
```
