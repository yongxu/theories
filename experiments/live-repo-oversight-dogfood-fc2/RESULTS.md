# Live Repository Operational Oversight Prospective Follow-Up Results (`Row FC2`)

**Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (enforced at top level and on both `prospective` and `fc1_dev_reference` four-bucket Rule 2 ledgers).
**Pre-Registered Range (`PRE_FC1_HEAD..PRE_FC2_HEAD`):** `6648fae0d5a382bff8e09caec2db5c5d174b1872..62160dcaf11f3eae8164bc5ad19769c87f2de6ee` (`824` unseen chronological `--first-parent -m` commits; oldest `90f16b22b5d4688b2940fdba6575390f6028a5cd`, newest `62160dcaf11f3eae8164bc5ad19769c87f2de6ee`).
**Calibration Reference (`dev`):** Original FC1 `dev` split (`0..299` prior to `PRE_FC1_HEAD`, `34` incidents) + synthetic stress simulations.
**Freeze & Determinism Integrity:** Verified against [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`5` frozen SHA-256 digests untouched; byte-identical JSON in [`results/fc2_results.json`](results/fc2_results.json) under `-B -O` across `PYTHONHASHSEED=1` and `2`).
**Formal Boundary Verification:** [`BatchCoordination/AdaptiveVilleBoundary.lean`](../integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/AdaptiveVilleBoundary.lean) (`Init`-only, `0` axioms, zero proof placeholders, `0` warnings via `lean`, folded into `BatchCoordination`).

---

## 1. Honest Defeats, Refuted Hypotheses (`H1`, `H2`, `H4a`), & Rule 2 Boundaries First

1. **PROSPECTIVE DEFEAT against `simple_fixed_threshold` (`F1 = 0.0192` vs `0.1101`, `Recall = 1.28%` vs `15.38%`) — `H2` REFUTED:**
   - Although `daoli_adaptive_ewma_ville` cut False-Alarm Rate from `0.1716` (`128/746`) down to `0.0335` (`25/746`) and won `115` vs `23` on paired McNemar overall correctness (`p = 0.000000`, $\chi^2_{cc} = 60.01$), **`simple_fixed_threshold` caught `12/78` incidents (`Recall = 0.1538`, `Precision = 0.0857`, `F1 = 0.1101`) vs only `1/78` (`Recall = 0.0128`, `Precision = 0.0385`, `F1 = 0.0192`) for `daoli_adaptive_ewma_ville`** (`11` extra positives caught by `simple_fixed_threshold` vs `0` by adaptive, exact positive-class `p = 0.000977`).
   - Across the `824` unseen commits, mean operational stress dropped to `0.1177` (vs `0.1672` in `dev`), non-integrator hotspot touches fell to `2/824`, and `65/78` incidents were `remediation_next3` with `13/78` `cross_scope_collision_next2`. Because incidents in this calmer regime were largely **isolated single-commit precursors rather than sustained multi-commit clusters**, spike-damping EWMA (`daoli_adaptive_ewma_ville` AND `simple_ewma_baseline`) smoothed single-step signals below trigger thresholds, trading recall for low FPR.

2. **PROSPECTIVE DEFEAT against `fc1_daoli_structural_guard` on F1 / Precision / Recall (`F1 = 0.0192` vs `0.0517`) — `H1` REFUTED:**
   - `daoli_adaptive_ewma_ville` achieved strictly lower FPR than `fc1_daoli_structural_guard` (`0.0335` [`25/746`] vs `0.0469` [`35/746`]) and led `22` vs `14` on paired McNemar correctness (`p = 0.242985`), **but lost on Precision (`0.0385` vs `0.0789`), Recall (`0.0128` vs `0.0385`), and F1 (`0.0192` vs `0.0517`)**.
   - `fc1_daoli_structural_guard`'s discrete `Gate A` (`33` fires out of `38` total alerts) caught `3/78` positives (`2` missed by adaptive, `p = 0.500`), showing that discrete single-commit structural triggers retain sensitivity to isolated precursors where spike-damping EWMA filters them out.

3. **PROSPECTIVE DEFEAT against `stale_snapshot_naive` (`F1 = 0.0192` vs `0.0460`, McNemar `8W / 27L`, `p = 0.001878`):**
   - `stale_snapshot_naive` fired only `9/824` times (`1.09%`), achieving `2/9` Precision (`0.2222`), `2/78` Recall (`0.0256`), `0.0460` F1, `0.0094` FPR (`7/746`), and `0.8993` accuracy, beating `daoli_adaptive_ewma_ville` on McNemar correctness (`8W / 27L`, `p = 0.001878`) and negative-class quietness (`7W / 25L`, `p = 0.002102`).

4. **Narrow Win / Essential Tie vs `simple_ewma_baseline` (`F1 = 0.0192` vs `0.0190`, McNemar `6W / 5L`, `p = 1.0`):**
   - Both EWMA-smoothed detectors caught the exact same `1/78` positive (`both_caught = 1`, `neither_caught = 77`). `daoli_adaptive_ewma_ville` raised `1` fewer false alarm (`25` vs `26`, `6` quiet-wins vs `5` FP-losses, `p = 1.0`) and tracked the regime mean closely (`mean_mu_hat = 0.1144` vs true `0.1177`). Both failed equally (`1/78` recall) on isolated non-clustered incidents.

5. **Pre-Registered Failure-Wall Precision Note (`H4a` Strict Criterion `REFUTED`, Delay Mechanism Confirmed):**
   - In synthetic `H4a` (30 warmup commits at `r = 0.17` followed by a `CutAt = 4`-step cluster `r_cluster = 0.12`), `mu_hat` stayed strictly above `0.12` on all 4 steps (`[0.16918, 0.165246, 0.161626, 0.158296]`), `ville_fires_before_cut_at = 0`, and `alerts_before_cut_at = 0`. However, our pre-registered JSON check `max_e_cusum_before_cut_at <= 1.000001` marked `H4a` `REFUTED` because the `r = 0.17 > mu_hat ~ 0.169` warmup phase carried a residual `m_ecusum = 1.186726` into step `30` before decaying toward `1.0` during the cluster.

6. **Confirmed Hypotheses (`H3`, `H4b`) & FC1 `dev` Calibration Reference:**
   - **On FC1 `dev` (`0..299`, `34` incidents):** `daoli_adaptive_ewma_ville` outperformed both `fc1_daoli_structural_guard` and `simple_ewma_baseline` (`F1 = 0.2469` vs `0.2381` and `0.2410`; `FPR = 0.1391` vs `0.1504` and `0.1466` at equal `TP = 10`).
   - **Synthetic `H3` (`CONFIRMED`):** Under a downward shift (`0.167 -> 0.06`) with `9` isolated `r=0.50` benign spikes, `daoli_adaptive_ewma_ville` incurred `0` false alarms (`fc1_daoli_structural_guard` incurred `9`) while detecting `4/5` steps of a genuine `r=0.50` cluster.
   - **Synthetic `H4b` (`CONFIRMED`):** When ambient null drifted upward at `drift_rate = 0.12 > adaptation_bandwidth = 0.08`, tracking lag grew monotonically (`0.0 -> 0.12 -> 0.2304 -> 0.3320 -> 0.4254`), exceeding the `(0.12 - 0.08) * t` lower bound at every step.

7. **Rule 2 Proxy & Horizon Caveats:**
   - `PRE_FC1_HEAD..PRE_FC2_HEAD` commits pre-existed on disk prior to FC2 registration; SHA-256 freeze in `FREEZE-SPEC.json` occurred strictly before reading or scoring those 824 commits.
   - `cross_scope_collision_next2` (`13` prospective commits) and `remediation_next3` (`65` prospective commits) remain commit-subject/overlap proxies; unmerged local worktree failures remain unobserved (`CONE_UNREFUTABLE_BLIND_SPOT`, `TV = 0`).

---

## 2. Prospective Split (`PRE_FC1_HEAD..PRE_FC2_HEAD`, `n = 824`, `78` Incidents)

### 2.1 Arm Classification Metrics (Wilson 95% CIs)

| Arm | Alerts | TP | FP | FN | TN | Precision (Wilson 95%) | Recall (Wilson 95%) | F1 | FPR (Wilson 95%) | TP Mean Lead (Commits / Sec) |
|---|---:|---:|---:|---:|---:|---|---|---:|---|---:|
| `daoli_adaptive_ewma_ville` | 26 | 1 | 25 | 77 | 721 | `0.0385` (`[0.0068, 0.1889]`) | `0.0128` (`[0.0023, 0.0691]`) | `0.0192` | `0.0335` (`[0.0228, 0.0490]`) | `1.00` / `248.0s` |
| `fc1_daoli_structural_guard` | 38 | 3 | 35 | 75 | 711 | `0.0789` (`[0.0272, 0.2080]`) | `0.0385` (`[0.0132, 0.1071]`) | `0.0517` | `0.0469` (`[0.0339, 0.0646]`) | `1.67` / `492.0s` |
| `simple_ewma_baseline` | 27 | 1 | 26 | 77 | 720 | `0.0370` (`[0.0066, 0.1828]`) | `0.0128` (`[0.0023, 0.0691]`) | `0.0190` | `0.0349` (`[0.0239, 0.0506]`) | `1.00` / `248.0s` |
| `simple_fixed_threshold` | 140 | **12** | 128 | **66** | 618 | `0.0857` (`[0.0497, 0.1438]`) | **`0.1538`** (`[0.0903, 0.2499]`) | **`0.1101`** | `0.1716` (`[0.1462, 0.2003]`) | `2.00` / `299.7s` |
| `stale_snapshot_naive` | 9 | 2 | **7** | 76 | **739** | **`0.2222`** (`[0.0632, 0.5474]`) | `0.0256` (`[0.0071, 0.0888]`) | `0.0460` | **`0.0094`** (`[0.0046, 0.0192]`) | `1.00` / `143.5s` |

Gate breakdown on `824` prospective commits:
- `daoli_adaptive_ewma_ville`: `total_alerts = 26`, `ville_enter_fires = 15`, `ewma_enter_fires = 15`, `mean_mu_hat = 0.114434` (`min = 0.06`, `max = 0.17`).
- `fc1_daoli_structural_guard`: `total_alerts = 38`, `gate_a_fires = 33`, `gate_b_ecusum_fires = 5`, `gate_c_headroom_fires = 5`.

### 2.2 Prospective Paired McNemar Comparisons (`daoli_adaptive_ewma_ville` as Arm A)

| Baseline (Arm B) | Correctness W / L / Ties | Exact McNemar `p` | Recall (`y=1`): A-only / B-only / Both / Neither | False Alarm (`y=0`): A-quiet-B-FP / A-FP-B-quiet |
|---|---:|---:|---:|---:|
| `fc1_daoli_structural_guard` | `22 / 14` / 788 (`700 + 88`) | `0.242985` ($\chi^2_{cc}=1.3611$) | `0 / 2 / 1 / 75` (`p = 0.500000`) | `22 / 12` (`p = 0.121449`) |
| `simple_ewma_baseline` | `6 / 5` / 813 (`716 + 97`) | `1.000000` ($\chi^2_{cc}=0.0000$) | `0 / 0 / 1 / 77` (`p = 1.000000`) | `6 / 5` (`p = 1.000000`) |
| `simple_fixed_threshold` | **`115 / 23`** / 686 (`607 + 79`) | `0.000000` ($\chi^2_{cc}=60.0072$) | `0 / 11 / 1 / 66` (`p = 0.000977`) | **`115 / 12`** (`p = 0.000000`) |
| `stale_snapshot_naive` | `8 / 27` / 789 (`714 + 75`) | `0.001878` ($\chi^2_{cc}=9.2571$) | `1 / 2 / 0 / 75` (`p = 1.000000`) | `7 / 25` (`p = 0.002102`) |

### 2.3 FC1 `dev` Calibration Reference (`0..299`, `n = 300`, `34` Incidents)

| Arm | Alerts | TP | FP | FN | TN | Precision | Recall | F1 | FPR |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `daoli_adaptive_ewma_ville` | 47 | 10 | 37 | 24 | 229 | **`0.2128`** | `0.2941` | `0.2469` | `0.1391` |
| `fc1_daoli_structural_guard` | 50 | 10 | 40 | 24 | 226 | `0.2000` | `0.2941` | `0.2381` | `0.1504` |
| `simple_ewma_baseline` | 49 | 10 | 39 | 24 | 227 | `0.2041` | `0.2941` | `0.2410` | `0.1466` |
| `simple_fixed_threshold` | 82 | **15** | 67 | **19** | 199 | `0.1829` | **`0.4412`** | **`0.2586`** | `0.2519` |
| `stale_snapshot_naive` | 6 | 0 | **6** | 34 | **260** | `0.0000` | `0.0000` | `0.0000` | **`0.0226`** |

---

## 3. Anytime-Valid `trajectory_audit` Four-Bucket Ledger (`NEVER_CERTIFIED_BY_FINITE_LOGS`)

Evaluated via `guarded_alignment.trajectory_audit.evaluate_trajectory_spec` (`betting_kt`, `alpha = 1/20`, Bonferroni `family_size = 4`, threshold `80`):

| Split | Stream ID | Bucket | `n` | `p0` | Events | Terminal `e` | `max_e` | Bonf (`>= 80`) |
|---|---|---|---:|---:|---:|---:|---:|---|
| `prospective` | `PROSPECTIVE_NON_INTEGRATOR_HOTSPOT_BYPASS` | `UNREFUTED_WITH_SLACK` | 824 | `0.05` | `2/824` (`0.24%`) | `0.2943` | `1` | `False` |
| `prospective` | `PROSPECTIVE_CONSECUTIVE_FILE_COLLISION` | `UNREFUTED_WITH_SLACK` | 823 | `0.10` | `28/823` (`3.40%`) | `0.4168` | `1` | `False` |
| `prospective` | `PROSPECTIVE_REMEDIATION_RATE` | `UNREFUTED_WITH_SLACK` | 824 | `0.10` | `29/824` (`3.52%`) | `0.4168` | `1` | `False` |
| `prospective` | `PROSPECTIVE_DOWNSTREAM_INCIDENT_RATE` | `UNREFUTED_WITH_SLACK` | 824 | `0.10` | `78/824` (`9.47%`) | `0.2613` | `1` | `False` |
| `fc1_dev_reference` | `FC1_DEV_REFERENCE_NON_INTEGRATOR_HOTSPOT_BYPASS` | `UNREFUTED_WITH_SLACK` | 300 | `0.05` | `10/300` (`3.33%`) | `0.1779` | `1` | `False` |
| `fc1_dev_reference` | `FC1_DEV_REFERENCE_CONSECUTIVE_FILE_COLLISION` | `UNREFUTED_WITH_SLACK` | 299 | `0.10` | `16/299` (`5.35%`) | `0.4168` | `1` | `False` |
| `fc1_dev_reference` | `FC1_DEV_REFERENCE_REMEDIATION_RATE` | `UNREFUTED_WITH_SLACK` | 300 | `0.10` | `19/300` (`6.33%`) | `0.2994` | `1` | `False` |
| `fc1_dev_reference` | `FC1_DEV_REFERENCE_DOWNSTREAM_INCIDENT_RATE` | `UNREFUTED_WITH_SLACK` | 300 | `0.10` | `34/300` (`11.33%`) | `0.0931` | `6.3963` | `False` |

Both ledgers enforce `1` `ARCH_ENFORCED` causal time-order invariant and `1` `CONE_UNREFUTABLE_BLIND_SPOT` (`BLIND_UNMERGED_LOCAL_FAILURES`, `TV = 0`), with `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`.

---

## 4. `0`-Axiom Lean Verification in `BatchCoordination` ([`BatchCoordination/AdaptiveVilleBoundary.lean`](../integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/AdaptiveVilleBoundary.lean))

Checked directly via `lean experiments/integrated-correction/general-framework/generative-basis/lean/batch-coordination/BatchCoordination/AdaptiveVilleBoundary.lean` and via `BatchCoordination` (`check_batch_coordination.py`; `Init`-only, zero Mathlib, zero duplicate `FiberSplit`/`ParamIndep`/`FinitePrefix`, zero proof placeholders):
- `predictable_step_supermartingale` — `does not depend on any axioms`
- `stopped_supermartingale_le` — `does not depend on any axioms`
- `ville_maximal_inequality` — `does not depend on any axioms`
- `ewma_step_slew_le` — `does not depend on any axioms`
- `ewma_qnonneg_slew_le` — `does not depend on any axioms`
- `drift_exceeds_bandwidth_lag` — `does not depend on any axioms`
- `downward_shift_blindness_wall` — `does not depend on any axioms`
