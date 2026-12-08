# Strategic Struggle & Asymmetric Game Dynamics Lab (`Row SD2`) — Held-Out Empirical Results

Generated deterministically by `sim_sd2.py --write` from the SHA-256 frozen configuration.

- Row: `SD2`; lab: `strategic-struggle-dynamics-lab`
- Held-out seeds: `93001..93080` (`N = 80` per arm, disjoint from dev calibration `4101..4120`)
- Frozen config SHA-256: `7d4c4f3fb55808523f2acbe298d206f81ea413f93652609568d66f80e77813d6`
- Frozen `sim_sd2.py` SHA-256: `fa17a6314a40e5160af673e0c86f843117359efdf1af9a668b639e0afc7aa085`
- Overall certification (`AGENTS.md` Rule 2): **`NEVER_CERTIFIED_BY_FINITE_LOGS`**
- Pre-registered criteria passed: **9 / 9**

Reproduce:
`PYTHONDONTWRITEBYTECODE=1 python3 -B -O experiments/strategic-struggle-dynamics-lab/sim_sd2.py --heldout`

Verify unit & freeze integrity suite:
`PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest discover -s experiments/strategic-struggle-dynamics-lab -v`

## 1. Pre-Registered Criteria Summary (`H-SD5` .. `H-SD8`)

| Criterion | Family | Verdict | Sign-Test p-value | Headline Metrics |
|---|---|---|---|---|
| `C5a_united_front_concession_and_swing_walls` | `H-SD5` | PASS | `1.323e-23` | peak_survival=76, isolated_left_wall_fails=80, over_concession_right_wall_fails=80, noise_transition_drop=0.6125 |
| `C5b_lianheng_cheapest_pivot_ordering` | `H-SD5` | PASS | `6.776e-21` | target_budget=10.8, cheapest_break_at_target=68, strongest_break_at_target=1 |
| `C6a_multifront_blotto_and_mobile_reserve_wall` | `H-SD6` | PASS | `3.309e-24` | k5_conc_wins=78, k5_unif_wins=0, k7_conc_wins=80, k7_unif_wins=0, mobile_reserve_wall_defends=80 |
| `C6b_endogenous_space_logistics_protraction` | `H-SD6` | PASS | `8.272e-25` | favorable_victories=80, capitulation_wall_collapses=80, interior_phase_cells=2 |
| `C6c_practice_probe_vs_passive_fibersplit` | `H-SD6` | PASS | `7.105e-15` | active_target_error=0.0, passive_target_error=0.5875 |
| `C7a_bayesian_signaling_separating_vs_pooling` | `H-SD7` | PASS | `8.272e-25` | low_effort_separating=0.0, high_effort_separating=0.9375, interior_transition_points=2 |
| `C7b_schelling_brinkmanship_inverted_u` | `H-SD7` | PASS | `7.064e-20` | peak_q=0.24, peak_beats_zero_seeds=77, peak_beats_high_seeds=80, high_risk_mean_ruin_rate=0.7675 |
| `C7c_coupled_ooda_interference_and_guard` | `H-SD7` | PASS | `8.272e-25` | high_tempo_ratio=6, unguarded_high_tempo_catastrophe=0.975, guarded_high_tempo_catastrophe=0.0225, invalidation_growth=0.5062 |
| `C8a_endogenous_wartime_self_capture_vs_airgap` | `H-SD8` | PASS | `8.272e-25` | unshielded_post_collapses=80, shielded_post_collapses=0, shielded_war_survivals=80, over_shield_war_wall_losses=80 |

## 2. Phase-Transition Sweeps & Stochastic Regimes

### `C5a_united_front_concession_and_swing_walls` (`H-SD5`)
- `concession_curve`: `[{"concession": 0.0, "survival_rate": 0.0, "neglected_defection_rate": 1.0}, {"concession": 0.12, "survival_rate": 0.0125, "neglected_defection_rate": 0.9875}, {"concession": 0.24, "survival_rate": 0.125, "neglected_defection_rate": 0.875}, {"concession": 0.36, "survival_rate": 0.8, "neglected_defection_rate": 0.2}, {"concession": 0.44, "survival_rate": 0.95, "neglected_defection_rate": 0.05}, {"concession": 0.56, "survival_rate": 1.0, "neglected_defection_rate": 0.0}, {"concession": 0.68, "survival_rate": 0.8, "neglected_defection_rate": 0.0}, {"concession": 0.8, "survival_rate": 0.0, "neglected_defection_rate": 0.0}]`
- `noise_curve`: `[{"swing_noise_std": 0.08, "survival_rate": 1.0}, {"swing_noise_std": 0.24, "survival_rate": 0.925}, {"swing_noise_std": 0.44, "survival_rate": 0.7375}, {"swing_noise_std": 0.68, "survival_rate": 0.5125}, {"swing_noise_std": 1.05, "survival_rate": 0.3875}]`

### `C5b_lianheng_cheapest_pivot_ordering` (`H-SD5`)
- `budget_curve`: `[{"budget": 5.0, "cheapest_pivot_break_rate": 0.0, "strongest_first_break_rate": 0.0}, {"budget": 7.0, "cheapest_pivot_break_rate": 0.0, "strongest_first_break_rate": 0.0}, {"budget": 9.0, "cheapest_pivot_break_rate": 0.3125, "strongest_first_break_rate": 0.0}, {"budget": 10.8, "cheapest_pivot_break_rate": 0.85, "strongest_first_break_rate": 0.0125}, {"budget": 12.2, "cheapest_pivot_break_rate": 1.0, "strongest_first_break_rate": 0.15}, {"budget": 15.0, "cheapest_pivot_break_rate": 1.0, "strongest_first_break_rate": 0.975}]`

### `C6a_multifront_blotto_and_mobile_reserve_wall` (`H-SD6`)
- `ratio_curve`: `[{"ratio": 0.54, "win_rate": 0.0}, {"ratio": 0.63, "win_rate": 0.0375}, {"ratio": 0.72, "win_rate": 0.975}, {"ratio": 0.81, "win_rate": 1.0}, {"ratio": 0.9, "win_rate": 1.0}]`
- `mobile_reserve_curve`: `[{"mobile_reserve": 0.0, "attacker_win_rate": 0.975}, {"mobile_reserve": 0.15, "attacker_win_rate": 0.2875}, {"mobile_reserve": 0.3, "attacker_win_rate": 0.0}, {"mobile_reserve": 0.45, "attacker_win_rate": 0.0}, {"mobile_reserve": 0.6, "attacker_win_rate": 0.0}]`

### `C6b_endogenous_space_logistics_protraction` (`H-SD6`)
- `phase_grid`: `[{"alpha_stretch": 0.25, "mu_mob": 0.03, "victory_rate": 0.0}, {"alpha_stretch": 0.25, "mu_mob": 0.07, "victory_rate": 0.0}, {"alpha_stretch": 0.25, "mu_mob": 0.09, "victory_rate": 0.025}, {"alpha_stretch": 0.25, "mu_mob": 0.13, "victory_rate": 1.0}, {"alpha_stretch": 0.75, "mu_mob": 0.03, "victory_rate": 0.0}, {"alpha_stretch": 0.75, "mu_mob": 0.07, "victory_rate": 0.0}, {"alpha_stretch": 0.75, "mu_mob": 0.09, "victory_rate": 0.6}, {"alpha_stretch": 0.75, "mu_mob": 0.13, "victory_rate": 1.0}, {"alpha_stretch": 1.25, "mu_mob": 0.03, "victory_rate": 0.0}, {"alpha_stretch": 1.25, "mu_mob": 0.07, "victory_rate": 0.1375}, {"alpha_stretch": 1.25, "mu_mob": 0.09, "victory_rate": 0.9375}, {"alpha_stretch": 1.25, "mu_mob": 0.13, "victory_rate": 1.0}, {"alpha_stretch": 1.75, "mu_mob": 0.03, "victory_rate": 0.0}, {"alpha_stretch": 1.75, "mu_mob": 0.07, "victory_rate": 0.575}, {"alpha_stretch": 1.75, "mu_mob": 0.09, "victory_rate": 1.0}, {"alpha_stretch": 1.75, "mu_mob": 0.13, "victory_rate": 1.0}]`

### `C6c_practice_probe_vs_passive_fibersplit` (`H-SD6`)
- `noise_curve`: `[{"probe_noise": 0.08, "active_error_rate": 0.0}, {"probe_noise": 0.18, "active_error_rate": 0.0}, {"probe_noise": 0.3, "active_error_rate": 0.0875}, {"probe_noise": 0.42, "active_error_rate": 0.2375}]`

### `C7a_bayesian_signaling_separating_vs_pooling` (`H-SD7`)
- `effort_curve`: `[{"effort_ratio": 0.4, "mean_separating_rate": 0.0, "mean_weak_feint_rate": 1.0}, {"effort_ratio": 0.65, "mean_separating_rate": 0.0026, "mean_weak_feint_rate": 0.996}, {"effort_ratio": 0.85, "mean_separating_rate": 0.1443, "mean_weak_feint_rate": 0.8373}, {"effort_ratio": 1.0, "mean_separating_rate": 0.4771, "mean_weak_feint_rate": 0.5061}, {"effort_ratio": 1.15, "mean_separating_rate": 0.7307, "mean_weak_feint_rate": 0.2463}, {"effort_ratio": 1.35, "mean_separating_rate": 0.8781, "mean_weak_feint_rate": 0.0873}, {"effort_ratio": 1.65, "mean_separating_rate": 0.9375, "mean_weak_feint_rate": 0.017}]`

### `C7b_schelling_brinkmanship_inverted_u` (`H-SD7`)
- `risk_curve`: `[{"risk_q": 0.0, "mean_payoff": -1.385, "mean_ruin_rate": 0.0}, {"risk_q": 0.08, "mean_payoff": -1.2465, "mean_ruin_rate": 0.103}, {"risk_q": 0.16, "mean_payoff": 0.709, "mean_ruin_rate": 0.183}, {"risk_q": 0.24, "mean_payoff": 2.2543, "mean_ruin_rate": 0.2535}, {"risk_q": 0.34, "mean_payoff": 2.1012, "mean_ruin_rate": 0.326}, {"risk_q": 0.48, "mean_payoff": -0.896, "mean_ruin_rate": 0.454}, {"risk_q": 0.64, "mean_payoff": -4.568, "mean_ruin_rate": 0.607}, {"risk_q": 0.82, "mean_payoff": -8.42, "mean_ruin_rate": 0.7675}]`

### `C7c_coupled_ooda_interference_and_guard` (`H-SD7`)
- `tempo_curve`: `[{"tempo_ratio": 1, "invalidation_rate": 0.475, "unguarded_catastrophe_rate": 0.475, "guarded_catastrophe_rate": 0.0226}, {"tempo_ratio": 2, "invalidation_rate": 0.7172, "unguarded_catastrophe_rate": 0.7172, "guarded_catastrophe_rate": 0.0336}, {"tempo_ratio": 3, "invalidation_rate": 0.8425, "unguarded_catastrophe_rate": 0.8425, "guarded_catastrophe_rate": 0.0325}, {"tempo_ratio": 4, "invalidation_rate": 0.9203, "unguarded_catastrophe_rate": 0.9203, "guarded_catastrophe_rate": 0.0281}, {"tempo_ratio": 6, "invalidation_rate": 0.975, "unguarded_catastrophe_rate": 0.975, "guarded_catastrophe_rate": 0.0225}, {"tempo_ratio": 8, "invalidation_rate": 0.9812, "unguarded_catastrophe_rate": 0.9812, "guarded_catastrophe_rate": 0.0312}]`

### `C8a_endogenous_wartime_self_capture_vs_airgap` (`H-SD8`)
- `pressure_curve`: `[{"crisis_pressure": 0.15, "unshielded_mean_x_e": 0.1843, "unshielded_post_collapse_rate": 0.0, "shielded_war_survival_rate": 1.0, "shielded_post_collapse_rate": 0.0}, {"crisis_pressure": 0.35, "unshielded_mean_x_e": 0.0626, "unshielded_post_collapse_rate": 0.3125, "shielded_war_survival_rate": 1.0, "shielded_post_collapse_rate": 0.0}, {"crisis_pressure": 0.55, "unshielded_mean_x_e": 0.0184, "unshielded_post_collapse_rate": 1.0, "shielded_war_survival_rate": 1.0, "shielded_post_collapse_rate": 0.0}, {"crisis_pressure": 0.75, "unshielded_mean_x_e": 0.005, "unshielded_post_collapse_rate": 1.0, "shielded_war_survival_rate": 1.0, "shielded_post_collapse_rate": 0.0}, {"crisis_pressure": 0.95, "unshielded_mean_x_e": 0.0013, "unshielded_post_collapse_rate": 1.0, "shielded_war_survival_rate": 1.0, "shielded_post_collapse_rate": 0.0}, {"crisis_pressure": 1.15, "unshielded_mean_x_e": 0.0003, "unshielded_post_collapse_rate": 1.0, "shielded_war_survival_rate": 0.925, "shielded_post_collapse_rate": 0.0}]`

## 3. Explicit Failure Walls (`ONLINE_REFUTED`, `NEVER_CERTIFIED_BY_FINITE_LOGS`)

- `WALL_H5_excessive_isolation_and_neglected_swing` (`ONLINE_REFUTED`): 80/80 seeds failed at concession=0.0; 80/80 seeds failed under over-concession=0.80.
- `WALL_H6_mobile_reserve_counter` (`ONLINE_REFUTED`): defender mobile reserve (rho=0.60) defeated inferior attacker concentration on 80/80 seeds.
- `WALL_H6_capitulation_no_mobilization` (`ONLINE_REFUTED`): 80/80 seeds collapsed when trading space without base mobilization (mu=0.01).
- `WALL_H8_over_shielded_wartime_paralysis` (`ONLINE_REFUTED`): 80/80 seeds lost wartime phase when error-channel floor=0.62 starved survival.

## 4. Honest Rule 2 Scope & Epistemic Boundaries (`验 ⊭` & `独 ⊭`)

- **Finite-log boundary (`验 ⊭`, `NEVER_CERTIFIED_BY_FINITE_LOGS`):** Passing 9/9 pre-registered criteria on 80 held-out deterministic seeds under frozen stochastic noise regimes demonstrates falsifiable phase-transition structure in simulation only; it never certifies open-world geopolitical or multi-agent safety.
- **Normative boundary (`独 ⊭`):** Strategic survival, signaling equilibrium, or replicator survival do not entail normative endorsement (`ParamIndep.not_entails`).
