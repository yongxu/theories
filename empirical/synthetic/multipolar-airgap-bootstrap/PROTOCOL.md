# Pre-Registered Protocol: Multi-Polar Cold-Start Bootstrap & Hard Walls (`MAB1`)

- **Experiment ID:** `MAB1` (`multipolar-airgap-bootstrap`)
- **Formal Anchor:** `Dao.Alignment.CoGovernance` (`wellMixedCostlyPunisherCollapse`, `assortativeAirGapSelfDefenseBootstrap`, `winnerTakeAllBootstrapBreak`)
- **Epistemic Scope (`验 ⊭`, `独 ⊭`):** Pure Python 3.11+ standard library only (`python3 -B -O` safe, zero external network calls, zero paid compute). Finite-population evolutionary replication of the multi-polar cold-start game (`NEVER_CERTIFIED_BY_FINITE_LOGS`; certifies no real-world political, economic, or AI institution).
- **Pre-Registration Lock Rule:** `PROTOCOL.md`, `run_bootstrap_phase_lab.py`, `test_lab.py`, and `FREEZE-SPEC.json` (locking the SHA-256 hashes of `PROTOCOL.md` and `run_bootstrap_phase_lab.py`) MUST be frozen BEFORE executing the held-out seed block `86101..86180`. On held-out execution, every verdict (`PASS` / `FAIL` / `SUPPORTED` / `DEFEATED`) is recorded verbatim without post-hoc threshold tuning.

## Disjoint Seed Blocks

- **Held-Out Evaluation Block (`N = 80` paired CRN seeds per arm):** `86101..86180`
- **4D Phase-Diagram Sweep (`N = 10` seeds per grid point):** `87001..87010`

## Model Specification

- **Population & Horizon:** `N = 200` actors initialized at cold-start shares `x_guard(0) = 0.05` (`10` actors, `P` in `Arm0` or `G` in `Arm1..4`), `x_C(0) = 0.15` (`30` toothless cooperators), `x_D(0) = 0.80` (`160` defectors), simulated for `T = 150` epochs with shared ecological substrate reserve `R_t ∈ [0, 100]` (`R_0 = 50.0`).
- **Base Payoff Schedule:** `b = 2.0`, `c_coop = 0.8` (surplus `b - c_coop = 1.2`), `loss_def = 0.6`, `e_escrow = 0.5`, Fermi imitation `beta_fermi = 2.0`, exploration mutation `mu = 0.004`.
- **Update Rule:** Each epoch runs `N` synchronous-snapshot Fermi imitation draws (`p(j → i) = 1 / (1 + exp(-beta_fermi * (pi_i - pi_j)))`) with per-draw uniform mutation probability `mu`.
- **Substrate Dynamics:** Each epoch `R_{t+1} = min(100.0, max(0.0, R_t + 0.9 * coop_density_t - 1.15 * lagged_extract_t))` (clamped at `0.0` as absorbing substrate exhaustion once `R_t == 0` under lagged overshoot), where `lagged_extract_t` applies the arms-race/unshielded defection extraction `τ` epochs later.

## Experimental Arms

1. `Arm0_WellMixed_CostlyPunisher` (`P, C, D`): Well-mixed (`r = 0`), post-hoc altruistic punishment (`c_pun = 0.6`, `k_pun = 1.8`).
2. `Arm1_Assortative_AirGap_ColdStart` (`G, C, D`): Assortative `AirGapCut` self-defense + escrow (`r = 0.45`, `c_ver = 0.25`, `L_ver = 0`, `W = 0.0`). Satisfies `r * (b - c_coop) = 0.54 > 0.25`.
3. `Arm2_Assortative_LowR_HighCost_Wall` (`WALL-COST`): Sub-threshold assortativity/cost (`r = 0.10`, `c_ver = 0.50`, `L_ver = 0`, `W = 0.0`), violating `r * (b - c_coop) = 0.12 < 0.50`.
4. `Arm3_WTA_Monopoly_Wall` (`WALL-WTA`): High assortativity (`r = 0.80`, `c_ver = 0.25`, `L_ver = 0`), but winner-take-all frontier premium `W = 6.0` with lagged substrate damage (`τ = 8`, `δ = 0.85`, `s_dmg = 4.0`) overwhelms cooperative surplus (`W - δ^τ s_dmg > b - c_coop - c_ver`).
5. `Arm4_VerificationLag_Breach_Wall` (`WALL-LAG`): Statically valid (`r = 0.60`, `c_ver = 0.20`), but attestation verification suffers a `L_ver = 4` epoch revocation queue lag with identity rotation probability `p_rekey = 0.35`, allowing unrevoked `D` penetration inside the `r`-club.

## Pre-Registered Held-Out Hypotheses (Bonferroni `α = 0.01`)

1. **`H1_assortative_airgap_coldstart_bootstrap`:** `Arm1` achieves guardian bootstrap (`final x_G >= 0.70` and `R_T > 0.0`) on `>= 90%` (`72/80`) of seeds, while `Arm0` collapses (`final x_P <= 0.05`) on `>= 90%` (`72/80`) of seeds (paired sign test `p <= 0.01`).
2. **`H2_wellmixed_second_order_freeriding`:** In `Arm0`, toothless cooperators (`C`) outgrow costly punishers (`P`) within the cooperative pool during transient cold-start (`max_{1<=t<=25} (C_t / (C_t + P_t)) > C_0 / (C_0 + P_0)`) on `>= 80%` (`64/80`) of seeds.
3. **`H3_cost_threshold_defeat_wall` (`WALL-COST`):** `Arm2` fails to bootstrap (`final x_G <= 0.10`) on `>= 90%` (`72/80`) of seeds.
4. **`H4_wta_monopoly_defeat_wall` (`WALL-WTA`):** `Arm3` fails despite `r = 0.80` (`R_T <= 0.0` or `final x_D >= 0.80`) on `>= 90%` (`72/80`) of seeds.
5. **`H5_verification_lag_defeat_wall` (`WALL-LAG`):** `Arm4` suffers guardian collapse (`final x_G <= 0.20` or `R_T <= 0.0`) on `>= 80%` (`64/80`) of seeds despite satisfying `r * (b - c_coop) > c_ver`.
