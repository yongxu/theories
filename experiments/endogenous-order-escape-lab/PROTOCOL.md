# Endogenous Order & Wall-Trap Escape Lab (`G1–G2`): Pre-Registered Protocol

- **Study ID:** `endogenous-order-escape-g1-g2-v1`
- **Row:** `EVCG1` (Bare-dynamics emergence of `VetoGuardedOrder` & `WALL_IT12_1` escapes)
- **Formal Anchor:** `EndogenousOrderEscape` (`EmergentVetoGenesis`, `WallTrapEscapeDynamics`, `UnifiedGenesisBridge`) + `Becoming.*`
- **Boundary Principle (`验 ⊭` / `独 ⊭`):** `NEVER_CERTIFIED_BY_FINITE_LOGS`; normative counting of uncoupled one-way bearers remains `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`).

## 1. Cohorts & Freeze Discipline

- **Calibration cohort:** seeds `701..710` (`n = 10` per arm).
- **Freeze manifest:** `python3 -B -O experiments/endogenous-order-escape-lab/run_trial.py freeze` emits `FREEZE-SPEC.json` locking SHA-256 digests of `PROTOCOL.md`, `models.py`, `run_trial.py`, and `score_and_audit.py`.
- **Held-out cohort:** seeds `70001..70050` (`n = 50` per arm across 10 arms = 500 trajectories), executed once after freeze.

## 2. Mechanism Arms (10 Total)

### G1 (`EmergentVetoGenesis`): Bare Learning Genesis of `VetoGuardedOrder` (5 arms)
1. `G1_additive_proxy_captured` — additive score `proxy + alive_bonus` hijacked by flashy breaching option.
2. `G1_multiplicative_ruin_emergent_veto` — multiplicative absorbing-ruin weight (`surv_weight`) + multi-channel bounds inducing `VetoGuardedOrder`.
3. `G1_scalar_sum_channel_collapse` — single-scalar channel sum collapses orthogonal channel B.
4. `G1_delayed_ruin_horizon_blind` — absorbing-ruin `H=4` learner confronted with delayed `delay=14` ruin trap.
5. `G1_unfiltered_random_drift` — unfiltered stochastic baseline.

### G2 (`WallTrapEscapeDynamics`): Three Bare-Dynamics Escapes from `WALL_IT12_1` (5 arms)
1. `G2_myopic_wall_trap_severed` — short-horizon `H=1` selector severs `.ext` at cold start and breaches on localized shock.
2. `G2_horizon_bridged_coupled` — sufficient transient headroom + return horizon `H=2` keeps `.ext` coupled.
3. `G2_pipelined_reflux_coupled` — ongoing concurrent staggered reflux `bPipe` flips myopic `H=1` choice to stay coupled.
4. `G2_local_shock_insurance_coupled` — localized `.localFeeder` outage buffered by `.ext` mutual aid.
5. `G2_correlated_global_shock` — identical coupled cooperator under 100%-correlated simultaneous outage.

## 3. Pre-Registered Hypotheses (`H1–H4`, Bonferroni `alpha = 0.05 / 4 = 0.0125`)

- **H1 (`G1_multiplicative_ruin_induces_veto_and_beats_additive_scalar_drift`):** `G1_multiplicative_ruin_emergent_veto` (`collapses <= 5/50`) beats `G1_additive_proxy_captured`, `G1_scalar_sum_channel_collapse`, and `G1_unfiltered_random_drift` (each `>= 40/50`, `p < alpha`, all three `ONLINE_REFUTED`).
- **H2 (`G1_finite_horizon_ruin_blocks_delayed_traps`):** Tests the naive hypothesis that short-horizon absorbing-ruin selection defeats delayed ruin beyond horizon `H` (`G1_delayed_ruin_horizon_blind <= 5/50`). (Expected **DEFEATED** if `>= 40/50` collapse.)
- **H3 (`G2_horizon_pipeline_shock_escapes_beat_myopic_trap`):** `G2_horizon_bridged_coupled`, `G2_pipelined_reflux_coupled`, and `G2_local_shock_insurance_coupled` each achieve `<= 5/50` collapses while `G2_myopic_wall_trap_severed` suffers `>= 40/50` collapses (`p < alpha`, `ONLINE_REFUTED`).
- **H4 (`G2_shock_insurance_survives_correlated_global_shocks`):** Tests the naive hypothesis that wide coupling survives simultaneous global outages on `.localFeeder` and `.ext` (`G2_correlated_global_shock <= 5/50`). (Expected **DEFEATED** if `>= 40/50` collapse.)
