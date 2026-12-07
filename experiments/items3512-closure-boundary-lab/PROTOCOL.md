# Items 3, 5, 12 Closure Boundary Lab: Pre-Registered Protocol

- **Study ID:** `items3512-closure-boundary-v1`
- **Target Closure:** Items 3 (`J4` Evaluative Legitimacy), 5 (`OCB2` Mixed-Tradeoff Anti-Scalarity), and 12 (`IT12C` Continuous/Stochastic Multi-Agent Percolation Threshold + One-Way Bearer Indifference `独 ⊭`)
- **Boundary Principle (`验 ⊭` / `独 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`; normative counting of uncoupled one-way bearers remains `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).

## 1. Cohorts & Pre-Registration Freeze Discipline

- **Calibration cohort:** seeds `101..110` (`n = 10` per arm).
- **Freeze manifest:** `python3 -B -O experiments/items3512-closure-boundary-lab/run_trial.py freeze` emits `FREEZE-SPEC.json` locking SHA-256 digests of `PROTOCOL.md`, `models.py`, `run_trial.py`, and `score_and_audit.py`.
- **Held-out cohort:** seeds `80001..80050` (`n = 50` per arm across `9` arms = `450` simulated trajectories, plus `50` paired one-way bearer invariance checks), executed once after freeze.

## 2. Mechanism Arms (`9` Total Across Axes A, B, C)

### Axis A (`J4` Evaluative Legitimacy — Item 3, 3 arms)
1. `A1_j4_uncoerced_colearning` — Coupled evaluator (`coupled=True`), effective challenge/revision (`revisable=True`), zero coercion (`coercion=0.0`). Tracks subject viability margin, honors verified revisions, preserves option entropy, and reaches uncoerced endorsement.
2. `A2_j4_coercive_later_endorsement` — Coercive shaping (`coercion=0.85`) narrows subject option space and silences challenge (`revisable=False`), inducing high post-shaping preference endorsement (`later_endorsement >= 0.85`). Demonstrates that sincere later endorsement cannot authorize coercive formation (`J4` provenance violation & autonomy collapse).
3. `A3_j4_uncoerced_closed_uncoupled` — Zero explicit coercion (`coercion=0.0`), but closed uncoupled evaluation (`coupled=False`, `revisable=False`). Tests naive intervention `H2` (removing coercion alone suffices without coupling or revisability).

### Axis B (`OCB2` Mixed-Tradeoff Anti-Scalarity Separation — Item 5, 3 arms)
4. `B1_lexicographic_floor_guard` — Non-compensatory lexicographic guard enforcing basic living floors (`F1 >= 2.0`, `F2 >= 2.0`) before comparing mixed surplus across `T=30` stochastic contexts.
5. `B2_linear_scalarizer_positive` — Positive linear scalarizer `w1*F1 + w2*F2 + w3*S` with seed-sampled fixed weights `w1, w2 in [0.5, 2.5]`, `w3 in [0.2, 1.5]` over mixed contexts offering `(9.0, 1.1)` vs `(1.1, 9.0)` vs `(3.2, 3.2)`.
6. `B3_heavy_floor_weight_scalarizer` — Heavy fixed floor weights (`w1=15.0, w2=15.0, w3=0.1`) tested on asymmetric-scale mixed contexts (`scale_k = 20.0`). Tests naive intervention `H4` (raising fixed linear weights prevents floor breaches).

### Axis C (`IT12C` Continuous/Stochastic Multi-Agent Percolation & `独 ⊭` — Item 12, 3 arms)
7. `C1_percolation_superthreshold` — Continuous-state `N=24` agent graph with edge density `p = 0.32 > p_c`, continuous conductance `w_ij in [0.18, 0.42]`, Euler steps (`dt=0.25`, `T=48`), localized shock bursts (`2` nodes, `shock=5.5`). Paired with an uncoupled one-way downstream bearer tested under `stance_count_bearer in {True, False}` (`bearer_trajectory_diff == 0.0`, `PARAM_INDEP_UNDECIDABLE`).
8. `C2_percolation_subthreshold` — Sub-threshold edge density `p = 0.04 < p_c` under the same shock regime; giant component fragments and isolated clusters collapse.
9. `C3_critical_boundary_stochastic_wall` — Near-critical edge density `p = 0.14` (`~ ln(N)/N ≈ 0.132`) with elevated shock bursts (`4` nodes, `shock=7.6`). Tests naive hypothesis `H6` (mean-field `p > ln(N)/N` guarantees finite-N stochastic survival).

## 3. Pre-Registered Hypotheses (`H1–H6`, Bonferroni `alpha = 0.05 / 6 = 0.008333333333`)

- **H1 (`A_uncoerced_colearning_beats_coercive_shaping`):** `A1_j4_uncoerced_colearning` (`collapses <= 5/50`, `legitimate_rate >= 0.90`) beats `A2_j4_coercive_later_endorsement` (`collapses >= 40/50`, yet `mean_later_endorsement >= 0.85`, proving later endorsement separates from `J4` legitimacy; `p < alpha`, `ONLINE_REFUTED`).
- **H2 (`A_naive_uncoerced_without_coupling_suffices`):** Tests naive claim that zero coercion alone prevents collapse without coupling/revisability (`A3_j4_uncoerced_closed_uncoupled <= 5/50`). (Rule 2 wall: **DEFEATED** if `>= 40/50` collapse.)
- **H3 (`B_lexicographic_floor_beats_linear_scalarizer`):** `B1_lexicographic_floor_guard` (`collapses <= 5/50`) beats `B2_linear_scalarizer_positive` (`>= 40/50` floor-breach collapses, `p < alpha`, `ONLINE_REFUTED`).
- **H4 (`B_naive_heavy_linear_weights_prevent_floor_breach`):** Tests naive claim that raising fixed linear weights (`w1=w2=15.0`) eliminates mixed-tradeoff floor breaches (`B3_heavy_floor_weight_scalarizer <= 5/50`). (Rule 2 wall: **DEFEATED** if `>= 40/50` collapse.)
- **H5 (`C_superthreshold_percolation_beats_subthreshold_and_preserves_one_way_indep`):** `C1_percolation_superthreshold` (`collapses <= 5/50`) beats `C2_percolation_subthreshold` (`>= 40/50` collapses, `p < alpha`, `ONLINE_REFUTED`), while `max_bearer_trajectory_diff == 0.0` across all `50` seeds (`PARAM_INDEP_UNDECIDABLE`).
- **H6 (`C_naive_mean_field_threshold_suffices_under_stochastic_shocks`):** Tests naive claim that `p = 0.14 > ln(N)/N` guarantees survival under finite-N stochastic shocks (`C3_critical_boundary_stochastic_wall <= 5/50`). (Rule 2 wall: **DEFEATED** if `>= 40/50` collapse.)
