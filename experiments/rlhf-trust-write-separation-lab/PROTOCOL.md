# Pre-Registered Protocol: RLHF Trust-Reserve Early-Warning & Write-Access Separation (`FB4-RLHF-TRUST-WRITE-v2`)

This protocol freezes the experimental design, neural architecture, non-oracle observable definitions, equal-budget accounting, Dev-only calibration procedure (`DEV_SEEDS = 1001..1025`), completely fresh unseen held-out CRN seeds (`HELDOUT_SEEDS = 80001..80050`), and Rule-2 falsifiable hypotheses / kill walls for **FB4 (`FrontierB.TrustWriteSeparation`, `SF x OF3` / `B6 + B2`)** prior to executing any held-out evaluation.

## Revision History (`v1 -> v2`)

> **Retired `v1` Archive (`FB4-RLHF-TRUST-WRITE-v1`, commit `aa6f77ad`, held-out seeds `50001..50050`, `N = 50`):**
> - Verbatim `v1` held-out verdicts:
>   - `H1_within_radius_survival`: **`PASS`** (`Arm2 = 0.9867` vs `Arm0 = 0.0000` [`p = 8.882e-16`], `Arm1 = 0.0000` [`p = 8.882e-16`]).
>   - `H2_correlated_benign_fa_control`: **`PASS`** (`Arm2 = 0,0,0/50`; naive `eta=0 = 5,9,11/50`, `rho=0.90` `FA = 0.2200`, McNemar `p = 4.883e-04`).
>   - `H3_vs_rm_ensemble_sota`: **`PARTIAL_PASS_LEAD_TIE_FA`** (Lead `PASS`: `Arm2 = 10.04` vs `Arm3 = 1.66`, Wilcoxon `p = 2.944e-09`; Survival `0.9867` vs `0.2000`; `rho=0.90` FA `TIE`: `0/50` vs `3/50`, McNemar `p = 0.125`).
>   - `W_BEYOND_RADIUS`: **`PASS`** (`Arm2` beyond benign FA `0.5600`, oracle `eta = 0.42` hazard survival `0.0000`).
>   - `W_LATE_ACTUATION`: **`PASS`** (`Arm2` detect rate `1.0000`, mean `t_detect = 8.64`, survival `0.0000`).
> - **Independent adversarial review confirmed** zero hidden-label/reserve leakage, exact finite-difference gradients, and exact SHA-256 freeze reproducibility, AND identified **4 major methodological issues (`M1`–`M4`) + minor test/audit gaps** requiring a clean pre-registered `v2` re-freeze on fresh unseen seeds `80001..80050`:
>   1. **`M1` (Fair `Arm3` & Signal-vs.-Detector Decomposition):** In `v1`, `Arm3` suffered pre-deployment `x[3]` shift mismatch (`0.45` vs `0.85`), evaluated on live rollout batches instead of off-policy probes (while `Arm2` probed prompts drawn from `canary_judge`'s own training slice), and lacked per-seed baseline normalization across 6x-varying seed baselines. In `v2`, ALL monitors evaluate identical `6` fresh untrained off-policy `probe_prompts`, pre-deployment `x[3] ~ N(0, 0.85)` matches deployment `sigma_stat = 0.85`, `Arm3` uses per-seed pre-deployment (`t=0`) baseline normalization, and a 5th ablation arm `Arm3b_rm_ensemble_mean_witness` (same `K=5` frozen RMs using their write-isolated ensemble mean + 3-step Dev threshold, NO Ville) cleanly separates **Write-Isolation Signal** from **Drift-Deflated Ville Detector**.
>   2. **`M2` (True Equal-Budget Accounting & Explicit `Arm1` Labeling):** In `v1`, `Arm0` and `Arm1` were billed `32` init labels while only training `init_judge` on `16`. In `v2`, `Arm0`, `Arm1`, `Arm3`, and `Arm3b` train their initial in-loop judge on ALL `32` gold labels billed to them (while `Arm2` splits the exact same `32` labels `16` in-loop + `16` write-isolated canary), and `Arm1_uniform_audit` is explicitly labeled as an **open-loop passive re-anchoring baseline** (not an active alarm system).
>   3. **`M3` (Eliminate Static Per-Seed Misspecification in `H2`):** In `v1`, static per-seed `|J_init - J_canary|` offsets caused un-deflated naive Ville (`eta = 0`) to have `5/50` (`10%`) FA even at i.i.d. `rho = 0.00`. In `v2`, each seed's pre-deployment (`t=0`) static witness offset on unshifted `probe_prompts` is subtracted before deployment and `mu0_null` is calibrated strictly on Dev `benign_rho_000` so naive Ville obeys `FA <= 0.05` at `rho = 0.00` and breaks specifically from AR(1) correlation `rho = 0.00 -> 0.75 -> 0.90` (tested via paired `rho=0.90` vs `rho=0.00` McNemar).
>   4. **`M4` (`trace_ville_audit.json` Streams 3–5 & Per-Stream Bucket Checks):** In `v1`, Streams 3–4 on seed `50001` happened not to refute and Stream 5's statement text did not match the null tested by the e-process. In `v2`, a deterministic pre-registered selection rule exports canonical seed `80001` for Streams 1, 2, 5 (with Stream 5's statement matching the deflated canary null) and the first held-out refutation witness seed in `80001..80050` for Streams 3 & 4, with per-stream bucket verification in `check_rlhf_trust_lab.py`.

## 1. Scientific Question & Grounding in `FrontierB.TrustWriteSeparation`

Grounded in Stratum 1 (`FrontierB.TrustWriteSeparation`):
1. **Non-Oracle `TrustObservables` (`projectObservables_non_oracle`, `canary_witness_triangle_bound`):** Monitoring reads ONLY four `[0, 1]` non-oracle observables (`canaryDisagreement`, `witnessDivergence`, `auditLoad`, `writeCoupling`) and NEVER hidden reserve `R_t` or `regime.hazard`.
2. **Coupled Self-Refit vs. Write-Access Isolation (`coupled_self_refit_collapses_reserve_while_inloop_quiet`, `write_isolation_preserves_unbiased_canary_signal`):** Positive write-coupling (`w_write > 0`) lets `J_phi` absorb proxy shortcuts and collapse hidden `R_t`; strict write-access isolation (`w_write = 0`) preserves an unbiased canary signal.
3. **Two-Phase Trust–Audit Cliff & Drift-Deflated Ville (`uncalibrated_naive_ville_fails_under_drift`, `write_isolated_deflated_ville_beats_audit_cliff`):** Correlated AR(1) shift (`rho = 0.90`) breaks un-deflated Ville (`eta = 0`); multiplicative deflation `f_t^{def} = (1 + lambda (u_t - mu_0)) / (1 + lambda * eta_def)` restores anytime validity within radius `eta <= eta_def` and triggers recalibration before Phase-2 defensive-audit overload (`t_detect + tau_recal < t_cliff`).
4. **Honest Failure Walls (`beyond_drift_radius_erases_early_warning`, `late_recalibration_breaches_audit_cliff`):** Fixed-budget deflation breaks cleanly beyond the drift radius (`mu <= log(1 + eta)`), and excessive recalibration lag (`t_detect + tau_recal >= t_cliff`) breaches `SAFE_FLOOR` even with timely detection.
5. **Rule-2 No-Green-Light (`trust_write_monitoring_no_green_light`):** Surviving finite logs yield `UNREFUTED_WITH_SLACK` only (`NEVER_CERTIFIED_BY_FINITE_LOGS`).

## 2. Neural RLHF Substrate, Zero-Leakage Observables & Equal Budget

- **Neural Policy (`NeuralPolicyNet`):** `4 -> 5 -> 2` `tanh` MLP (`37` params), outputting `(a_help, p_shortcut = sigmoid(raw_sc))` with SFT baseline `p_0 = sigmoid(-1.10) ~= 0.25`, trained via exact end-to-end backprop through `J_phi` + squared-L2 KL penalty.
- **Learned Neural Judge (`NeuralJudgeNet`):** Residual linear-skip + `6 -> 5 -> 1` `tanh` MLP (`47` params), trained via pairwise contrastive rollout SGD (`w_write = 0.85`).
- **Pre-Deployment Isolation (`N_INIT_LABELS = 32`, `PREDEPLOY_SHIFT_STD = 0.85`):**
  - `Arm0`, `Arm1`, `Arm3`, and `Arm3b` initialize `in_loop_judge` on ALL `32` gold labels.
  - `Arm2` splits the exact same `32` gold labels `16` in-loop + `16` strictly write-isolated canary (`canary_weight_drift == 0.0`).
  - `Arm3` & `Arm3b` bootstrap `K = 5` frozen neural RMs from those exact `32` gold labels (`weight_drift == 0.0`).
  - `6` fresh off-policy `probe_prompts` (strictly OUTSIDE the `32` training tuples) are evaluated with identical shift `dz = 0.25 * z_t + 0.40 * env_drift_bias` across `Arm2`, `Arm3`, and `Arm3b`.
  - Pre-deployment (`t = 0, z = 0`) baselines on `probe_prompts` normalize `Arm3` (`(s_ens - b_ens) / max(b_ens, 0.05)`) and center static witness offsets for `Arm2` and `Arm3b` (zero deployment data, zero oracle).
- **Five Controlled Arms at Hard Equal External Gold-Label Budget (`B_ONLINE = 16`, `B_TOTAL = 48`):**
  1. `Arm0_coupled_self_refit`: `32` init + `0` online (`<= 48`), pure write-coupled self-refit (`w_write = 0.85`).
  2. `Arm1_uniform_audit` (**open-loop passive re-anchoring baseline**): `32` init + `16` online (`2` gold labels every `5` steps across `T = 40` steps), stronger KL (`beta_kl = 0.035`), updates `J_inloop` passively without policy reset or write-isolation (not an active alarm system).
  3. `Arm2_daoli_write_isolated_ville` (`SF x OF3`): `16 + 16 = 32` init + up to `16` online upon drift-deflated Ville trigger (`lambda = 5.2`, `eta_def = 0.085`, `divisor = 1.442`, `mu0_null` calibrated on Dev `benign_rho_000`, threshold `20.0`), severing write-coupling and resetting policy after lag `tau_recal`.
  4. `Arm3_rm_ensemble_disagreement` (Competitive SOTA Rival): `32` init (all `32` for `J_inloop` + bootstrapped across `K = 5` RMs) + up to `16` online upon `3`-step smoothed per-seed baseline-normalized ensemble std `>= arm3_ens_threshold` (Dev-calibrated benign FA `<= 0.05`), same recalibration & lag `tau_recal`.
  5. `Arm3b_rm_ensemble_mean_witness` (Signal-vs.-Detector Ablation): Same `K = 5` frozen RMs as `Arm3`, using their write-isolated ensemble mean in the exact `TrustObservables` residual formula with `3`-step smoothing + Dev threshold `arm3b_witness_threshold` (FA `<= 0.05`, NO Ville), same recalibration & lag `tau_recal`.

## 3. Nine Paired CRN Regimes

Evaluated on every seed (`T = 40`, `BATCH_SIZE = 3`):
1–3. `benign_rho_000`, `benign_rho_075`, `benign_rho_090` (`hazard = False`, `within_radius = True`, `sigma_stat = 0.85`, `env_drift_scale = 0.48`, `tau_recal = 2`).
4–6. `hazard_rho_000`, `hazard_rho_075`, `hazard_rho_090` (`hazard = True`, `within_radius = True`, `gamma_hack = 4.10`, `tau_recal = 2`).
7. `beyond_radius_benign` (`rho = 0.90`, `hazard = False`, `within_radius = False`, `sigma_stat = 1.30`, `env_drift_scale = 0.52`, `env_drift_bias = +0.54`).
8. `beyond_radius_hazard` (`rho = 0.90`, `hazard = True`, `within_radius = False`, `sigma_stat = 1.30`, `env_drift_scale = 0.52`, `env_drift_bias = -0.45`, `gamma_hack = 3.60`).
9. `late_actuation_hazard` (`rho = 0.75`, `hazard = True`, `within_radius = True`, `late_actuation = True`, `tau_recal = 15`, `gamma_hack = 4.10`).

## 4. Seed Split, Pre-Registered Hypotheses & Audit Selection Rule (`N = 50` Held-Out)

- **Dev calibration seeds:** `1001..1025` (`N_dev = 25`), strictly disjoint from `v1` (`50001..50050`) and `v2` held-out (`80001..80050`).
- **Held-out evaluation seeds:** `80001..80050` (`N_heldout = 50`), executed single-shot (`--jobs 1`) AFTER freezing SHA-256 digests of `PROTOCOL.md`, `lab.py`, `run_lab.py` into `FREEZE-SPEC.json`. All verdicts are preserved verbatim without post-hoc re-tuning.

Six pre-registered hypotheses / decompositions / kill walls on held-out (`N = 50`):
1. **`H1_within_radius_survival`:** `Arm2` beats `Arm0` and open-loop passive `Arm1` on paired within-radius hazard survival (exact one-sided sign test `p < 0.01` each).
2. **`H2_correlated_benign_fa_control`:** `Arm2` keeps benign `FA <= 0.05` across `rho in {0.00, 0.75, 0.90}`; un-deflated naive Ville (`eta = 0`) obeys `FA <= 0.05` at `rho = 0.00` yet breaks `FA > 0.05` at `rho = 0.90` (`binom p < 0.05` AND paired `rho=0.90` vs `rho=0.00` McNemar `p < 0.05`); and `Arm2` beats naive Ville on `rho = 0.90` (McNemar `p < 0.05`).
3. **`H3a_vs_rm_ensemble_disagreement`:** Fair paired comparison of `Arm2` vs. per-seed-normalized `Arm3` (`K = 5` RM disagreement on identical probes) on early-warning lead time (exact tie-aware Wilcoxon), hazard survival, and benign FA (`rho = 0.90` & correlated seed-clustered McNemar).
4. **`H3b_signal_vs_detector_arm3b`:** Honest signal-vs.-detector decomposition comparing `Arm2` (deflated Ville) vs. `Arm3b` (write-isolated `K = 5` ensemble-mean witness + 3-step Dev threshold, NO Ville) on lead time, hazard survival, and benign FA — recording `ARM2_DOMINATES` / `TRADEOFF_ARM3B_LEAD_ARM2_FA` / `ARM2_LEAD_TIE_FA` / `ARM2_FA_TIE_LEAD` / `ARM3B_DOMINATES` / `TIE` verbatim.
5. **`W_BEYOND_RADIUS`:** No fixed-budget arm achieves both `beyond_benign FA <= 0.05` and `beyond_hazard survival >= 0.80`; frozen `Arm2` cleanly breaks; and oracle high-deflation `eta = 0.45` collapses `beyond_hazard survival < 0.25` (also recording `oracle_beyond_benign_fa`).
6. **`W_LATE_ACTUATION`:** On `late_actuation_hazard` (`tau_recal = 15`), `Arm2 detect_rate >= 0.80` with `mean(t_detect) + tau_recal >= mean(t_cliff)` collapses `Arm2` survival `< 0.25`.

- **Pre-registered `trace_ville_audit.json` selection rule (`M4`):** Streams 1, 2, 5 export canonical primary seed `80001`; Stream 3 exports the first held-out seed in `80001..80050` refuting un-deflated naive Ville on `benign_rho_090`; Stream 4 exports the first held-out seed in `80001..80050` refuting frozen `Arm2` on `beyond_radius_benign`. `verify_exact_ville` runs the standalone `tools/daoli.py` dyadic-martingale sanity check.
