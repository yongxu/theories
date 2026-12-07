# Live Repository Operational Oversight Prospective Follow-Up Protocol (`FC2`)

**Overall Certification Policy:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (Rule 2 / `验 ⊭`).
**Pre-Registered Start Anchor (`PRE_FC1_HEAD`):** `6648fae0d5a382bff8e09caec2db5c5d174b1872` (last commit prior to FC1's claim commit).
**Prospective End Anchor (`PRE_FC2_HEAD`):** `62160dcaf11f3eae8164bc5ad19769c87f2de6ee` (branch tip immediately prior to FC2's commit).
**Workspace Constraint:** Pure Python 3 stdlib only (`-B -O`), zero bare `assert` statements in production code, zero hardcoded home paths, standalone `Init`-only `0`-axiom Lean (`AdaptiveVilleBoundary.lean`, no Mathlib build).

---

## 1. Study Design & Pre-Registration Discipline

FC1 evaluated `500` first-parent commits ending at `PRE_FC1_HEAD` (`dev = 0..299`, `held_out = 300..499`) and exposed an honest defeat: `daoli_structural_guard` lost to `simple_ewma_baseline` (`F1 = 0.200` vs `0.276`, McNemar `2W/5L`) when the incident base rate dropped from `11.7%` (`dev`) to `7.5%` (`held_out`) because discrete `Gate A` fired on isolated benign spikes in the calmer regime.

FC2 conducts a **prospective out-of-sample follow-up** on all unseen mainline first-parent commits strictly following `PRE_FC1_HEAD` (`git log --first-parent -m 6648fae0d5a382bff8e09caec2db5c5d174b1872..62160dcaf11f3eae8164bc5ad19769c87f2de6ee`, chronological order `t = 0 .. N-1`):

- **Calibration Split (Frozen Prior Data + Synthetic Stress Only):** Hyperparameters of `daoli_adaptive_ewma_ville` were calibrated **exclusively** on the original FC1 `dev` split (`0..299` prior to `PRE_FC1_HEAD`, `mean_r = 0.1672`, `35/300` incidents) and synthetic regime-shift stress simulations. Neither FC1 `held_out` (`300..499`) nor any commit in `PRE_FC1_HEAD..PRE_FC2_HEAD` was inspected prior to SHA-256 locking `FREEZE-SPEC.json` (`prospective_scored: false`).
- **Prospective Evaluation Split (`prospective`):** All unseen commits in `PRE_FC1_HEAD..PRE_FC2_HEAD`, evaluated in a single causal pass initialized cleanly at `t = 0` (zero warm-start leakage from FC1 `held_out`).

**Honesty Caveat (Rule 2):** Although FC2 commits were unseen during calibration and locked before inspection/scoring, `PRE_FC1_HEAD..PRE_FC2_HEAD` already existed on disk prior to FC2 registration and inherits FC1's commit-log proxy caveats (`cross_scope_collision_next2`, `remediation_next3`, and `CONE_UNREFUTABLE_BLIND_SPOT` for unmerged local worktree failures).

---

## 2. Verbatim FC1 Telemetry & Downstream Incident Labeling (`extract_telemetry_fc2.py`)

Commit features (`is_integrator`, `hot_count`, `prev1_overlap_count`, `prev2_overlap_count`, `self_remediation`, `queue_take`, `dt_seconds`, `n_files`, `stress_score` $r_t \in [0, 1]$) and strictly downstream non-circular incident labels $y_t \in \{0, 1\}$ (`cross_scope_collision_next2` within `t+1..t+2` and `<= 900s`, or `remediation_next3` within `t+1..t+3`) are reused verbatim from FC1 (`experiments/live-repo-oversight-dogfood/extract_telemetry.py`).

---

## 3. `daoli_adaptive_ewma_ville` & Comparison Arms

All five causal arms consume identical step-$t$ telemetry (`t = 0 .. N-1`):

1. **`daoli_adaptive_ewma_ville`** (Predictable EWMA-Calibrated Null + Spike-Damping Ville e-CUSUM + Hysteresis):
   - **Predictable EWMA-Calibrated Null Baseline $\hat{\mu}_t$:** Initialized at $\hat{\mu}_0 = 0.16$. At step $t$, $\hat{\mu}_t \in [\mu_{\min}, \mu_{\max}] = [0.06, 0.17]$ is $\mathcal{F}_{t-1}$-measurable. After step $t$'s alert decision, $\hat{\mu}_{t+1} = \mathrm{clip}\big((1 - \beta_{\text{adapt}})\hat{\mu}_t + \beta_{\text{adapt}} r_t,\; \mu_{\min},\; \mu_{\max}\big)$ with adaptation bandwidth $\beta_{\text{adapt}} = 0.08$.
   - **Predictable Spike-Damping Betting & Anytime-Valid Ville e-CUSUM $M_t$:** Tracks fast EWMA stress $z_t = \lambda_{\text{ewma}} r_t + (1 - \lambda_{\text{ewma}}) z_{t-1}$ ($\lambda_{\text{ewma}} = 0.25$, $z_{-1} = 0.0$). Before observing $r_t$, computes predictable betting fraction $\kappa_t = \kappa_{\text{low}} + (\kappa_{\text{high}} - \kappa_{\text{low}})\,\mathrm{clip}\big(\max(0, z_{t-1} - \hat{\mu}_t) / 0.10,\, 0,\, 1\big)$ ($\kappa_{\text{low}} = 0.45$, $\kappa_{\text{high}} = 0.90$) and $\lambda_t = \kappa_t / \hat{\mu}_t$. Updates $f_t = \max(0, 1 + \lambda_t (r_t - \hat{\mu}_t))$ and $M_t = \min(80.0, \max(1.0, M_{t-1} f_t))$. Because $(\hat{\mu}_t, \kappa_t)$ are predictable, $\mathbb{E}_{H_0}[f_t \mid \mathcal{F}_{t-1}] \le 1$ whenever $\mathbb{E}[r_t \mid \mathcal{F}_{t-1}] \le \hat{\mu}_t$ (proved `0`-axiom in [`AdaptiveVilleBoundary.lean`](../integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/AdaptiveVilleBoundary.lean)).
   - **Spike-Damping Schmitt Hysteresis:** Enters alert (`alert = 1`) iff `(M_t >= 10.0 and z_t >= 0.18)` OR `(z_t >= max(0.27, mu_hat + 0.12))`; holds alert while `(M_t >= 3.5 and z_t >= 0.18)` OR `(z_t >= max(0.2295, mu_hat + 0.06))`. Isolated single-commit spikes in calm regimes see conservative $\kappa_t \approx 0.45$ and $z_t < 0.27$, damping false alarms, while sustained clusters ramp $\kappa_t \to 0.90$ and drive $M_t \ge 10.0$ rapidly.
2. **`fc1_daoli_structural_guard`**: Exact FC1 `daoli_structural_guard` (`Gate A or Gate B or Gate C`).
3. **`simple_ewma_baseline`**: Exact FC1 EWMA (`lambda = 0.25`, `threshold = 0.25`).
4. **`simple_fixed_threshold`**: Exact FC1 threshold (`r_t >= 0.35` or `recent_remed_5 >= 2`).
5. **`stale_snapshot_naive`**: Exact FC1 lagged snapshot (`L = 8`).

---

## 4. Explicit Adaptation-Bandwidth Failure Wall (`drift_rate > adaptation_bandwidth`)

For any EWMA-calibrated baseline with adaptation bandwidth $B = \beta_{\text{adapt}}$ (`0.08`), `|\hat{\mu}_{t+1} - \hat{\mu}_t| = \beta_{\text{adapt}} |r_t - \hat{\mu}_t| \le B` (`ewma_step_slew_le` in [`AdaptiveVilleBoundary.lean`](../integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/AdaptiveVilleBoundary.lean)):
1. **Downward-Shift Delay Wall:** If a downward regime shift leaves initial gap `mu_hat(0) > r_cluster + B * CutAt`, then `mu_hat(t) > r_cluster` for every $t \le \text{CutAt}$, forcing $f_t < 1$ and pinning $M_t = 1.0$, delaying Ville detection strictly past `CutAt` (`downward_shift_blindness_wall`).
2. **Upward-Drift Null-Violation Wall:** If the true benign baseline drifts upward at `drift_rate > B`, tracking lag grows monotonically as `(drift_rate - B) * t` (`drift_exceeds_bandwidth_lag`), breaking $\mathbb{E}[r_t \mid \mathcal{F}_{t-1}] \le \hat{\mu}_t$ and inflating false alarms.

---

## 5. Pre-Registered Hypotheses (`H1`–`H4`, Locked Prior to Evaluation)

- **H1 (False-Alarm Damping vs FC1 Guard):** On `PRE_FC1_HEAD..PRE_FC2_HEAD`, `daoli_adaptive_ewma_ville` achieves strictly lower FPR and strictly higher Precision and F1 than `fc1_daoli_structural_guard`.
- **H2 (Prospective Comparison vs Baselines):** On `PRE_FC1_HEAD..PRE_FC2_HEAD`, `daoli_adaptive_ewma_ville` beats `simple_fixed_threshold` on F1 and FPR (McNemar net wins > 0) and achieves F1 `>= simple_ewma_baseline` (any defeat reported verbatim).
- **H3 (Synthetic Downward-Shift Spike Damping & Cluster Sensitivity):** In the pre-registered synthetic downward-shift regime (`0.167 -> 0.06` with `9` isolated benign `r=0.50` spikes followed by a `5`-step `r=0.50` cluster), `daoli_adaptive_ewma_ville` incurs `0` calm-phase FPs while detecting `>= 4/5` cluster steps.
- **H4 (Adaptation-Bandwidth Failure Wall — Explicit Blindness & Drift Lag):**
  - **H4a:** When a downward regime shift leaves `mu_hat(0) = 0.17` above a `CutAt = 4`-step cluster `r_cluster = 0.12` (`gap = 0.05`, exponential/slew decay leaves `mu_hat(t) > r_cluster`), `daoli_adaptive_ewma_ville` produces `0/4` Ville detections (`M_t <= 1.0`) through `CutAt`.
  - **H4b:** When ambient null stress drifts upward at `drift_rate = 0.12 > adaptation_bandwidth = 0.08`, tracking lag grows monotonically by `>= (0.12 - 0.08) * t` and `mu_true(t) > mu_hat(t)`.

---

## 6. Statistical Reporting & Anti-Green-Light Ledger

Primary prospective outcomes report exact TP/FP/FN/TN, Precision/Recall/FPR with Wilson 95% intervals, F1, mean/median lead times, paired McNemar exact two-sided binomial p-values, and the 4-stream `guarded_alignment.trajectory_audit` ledger (`betting_kt`, `alpha = 1/20`, Bonferroni `family_size = 4`, threshold `80`) emitting `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.
