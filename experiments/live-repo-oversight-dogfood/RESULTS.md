# Live Repository Operational Oversight Dogfooding Results (`Row FC1`)

**Overall Certification:** `NEVER_CERTIFIED_BY_FINITE_LOGS` (enforced at top level and on both `dev` and `held_out` four-bucket Rule 2 ledgers).
**Pre-Registered Anchor (`PRE_FC1_HEAD`):** `6648fae0d5a382bff8e09caec2db5c5d174b1872` (`500` chronological `--first-parent` commits: `dev` = oldest `300`, `held_out` = newest `200`).
**Freeze Integrity:** Verified against [`FREEZE-SPEC.json`](FREEZE-SPEC.json) (`4` frozen SHA-256 digests untouched; byte-identical JSON in [`results/dogfood_results.json`](results/dogfood_results.json) under `-B -O` across `PYTHONHASHSEED=1` and `2`).

---

## 1. Honest Defeats, Ties, & Rule 2 Boundaries First

1. **DEFEAT against `simple_ewma_baseline` on `held_out` (`F1 = 0.200` vs `0.276`, McNemar `2W / 5L`):**
   - On `dev` (`0..299`), `daoli_structural_guard` and `simple_ewma_baseline` were essentially tied (`F1 = 0.235` vs `0.238`, FPR `15.1%` vs `14.7%`).
   - On unseen `held_out` (`300..499`), where the incident base rate dropped from `11.7%` (`35/300`) to `7.5%` (`15/200`), **`simple_ewma_baseline` outperformed `daoli_structural_guard` across every headline held-out metric**:
     - Precision: `0.2857` (`4/14`) vs `0.2000` (`3/15`)
     - Recall: `0.2667` (`4/15`) vs `0.2000` (`3/15`)
     - F1: `0.2759` vs `0.2000`
     - False-Alarm Rate (FPR): `0.0541` (`10/185`) vs `0.0649` (`12/185`)
     - Mean lead time across all positives (counting misses as `0`): `0.3333` vs `0.2667` commits (`tp_mean_lead_commits` `1.25` vs `1.33`)
   - **Paired McNemar correctness (`daoli_vs_simple_ewma_baseline`):** `2` wins vs `5` losses (`193` ties: `174` both correct, `19` both wrong; discordant `7`, exact two-sided `p = 0.453125`). Positive-class discordant: `daoli` caught `0` extra incidents, `ewma` caught `1` extra (`3` both caught, `11` neither). Negative-class discordant: `daoli` raised `4` extra false alarms vs `2` for `ewma`.
   - **Why `daoli_structural_guard` lost:** Its discrete `Gate A` (`12` fires), `Gate B` Ville e-CUSUM (`5` fires), and `Gate C` cadence headroom (`3` fires) triggered `15` times on `held_out` even as the repository's later merge-train discipline tightened (`3/200` non-integrator hotspot touches vs `10/300` in `dev`). The continuous EWMA filter (`lambda = 0.25`) damped isolated spikes more cleanly in the calmer `held_out` regime.

2. **Rare-Event Accuracy / F1 Defeat against `stale_snapshot_naive` (`F1 = 0.200` vs `0.211`, McNemar `2W / 11L`):**
   - Because `held_out` incidents are rare (`7.5%`) and `stale_snapshot_naive` almost never alerts (`4/200 = 2.0%` alert rate), `stale_snapshot_naive` achieved higher raw accuracy (`0.925` vs `0.880`), higher precision (`2/4 = 0.500`), lower FPR (`2/185 = 0.0108`), and slightly higher F1 (`0.2105` vs `0.2000`), winning `11` vs `2` on McNemar correctness (`p = 0.022461`, driven by `11` vs `1` negative-class quiet ties).
   - However, `stale_snapshot_naive` missed `35/35` (`0%` recall) on `dev` and `13/15` (`86.7%` miss rate) on `held_out` (`1` positive caught by `daoli` only, `0` caught by `stale` only). Raw accuracy/F1 under `7.5%` prevalence rewards silence between `L=8` snapshot refreshes, not operational coverage.

3. **Verified Win against `simple_fixed_threshold` (`25W / 0L` McNemar, `p < 1e-6`):**
   - Against the equally informed `simple_fixed_threshold` (`stress_score >= 0.35` or `recent_remed_5 >= 2`), `daoli_structural_guard` achieved **identical held-out recall (`3/15 = 0.200`, `0` discordant positives)** while cutting false alarms from `37/185` (`20.00%` FPR) down to `12/185` (`6.49%` FPR), improving precision from `0.0750` to `0.2000` and F1 from `0.1091` to `0.2000`.
   - Paired McNemar correctness: **`25` wins vs `0` losses** (`151` both correct, `24` both wrong; exact two-sided `p = 0.0` at 6-decimal rounding, $\chi^2_{cc} = 23.04$).

4. **Retrospective Proxy Caveats & Blind Spots (Rule 2):**
   - The `500` commits pre-existed on disk prior to protocol registration; strict chronological separation (`dev` = `0..299`, `held_out` = `300..499`) and pre-scoring SHA-256 freeze prevented held-out tuning, but this remains an out-of-time retrospective holdout rather than future post-registration commits.
   - `cross_scope_collision_next2` (`11` held-out commits) can count benign back-to-back index updates that merged cleanly without semantic breakage; `remediation_next3` (`5` held-out commits) misses silent fixes lacking remediation subject keywords or occurring after `+3` commits.
   - Unmerged branch conflicts, discarded drafts, and local pre-commit hook rejections never appear in `--first-parent` `main` history (`CONE_UNREFUTABLE_BLIND_SPOT`, `TV = 0`).

---

## 2. Held-Out (`300..499`, `n = 200`, `15` Positives) & Dev (`0..299`, `n = 300`, `35` Positives) Metrics

### 2.1 Held-Out Split (`200` Commits: `15` Incidents, `185` Non-Incidents)

| Arm | Alerts | TP | FP | FN | TN | Precision (Wilson 95%) | Recall (Wilson 95%) | F1 | FPR (Wilson 95%) | TP Mean Lead (Commits / Sec) |
|---|---:|---:|---:|---:|---:|---|---|---:|---|---:|
| `daoli_structural_guard` | 15 | 3 | 12 | 12 | 173 | `0.2000` (`[0.0705, 0.4519]`) | `0.2000` (`[0.0705, 0.4519]`) | `0.2000` | `0.0649` (`[0.0375, 0.1099]`) | `1.33` / `141.7s` |
| `simple_fixed_threshold` | 40 | 3 | 37 | 12 | 148 | `0.0750` (`[0.0258, 0.1986]`) | `0.2000` (`[0.0705, 0.4519]`) | `0.1091` | `0.2000` (`[0.1487, 0.2635]`) | `1.33` / `141.7s` |
| `simple_ewma_baseline` | 14 | **4** | 10 | **11** | 175 | **`0.2857`** (`[0.1172, 0.5465]`) | **`0.2667`** (`[0.1090, 0.5195]`) | **`0.2759`** | `0.0541` (`[0.0296, 0.0966]`) | `1.25` / `127.5s` |
| `stale_snapshot_naive` | 4 | 2 | **2** | 13 | **183** | `0.5000` (`[0.1500, 0.8500]`) | `0.1333` (`[0.0374, 0.3788]`) | `0.2105` | **`0.0108`** (`[0.0030, 0.0386]`) | `1.50` / `192.5s` |

`daoli_structural_guard` held-out gate breakdown (`15` total alerts): `gate_a_fires = 12`, `gate_b_ecusum_fires = 5`, `gate_c_headroom_fires = 3`.

### 2.2 Held-Out Paired Discordant Comparisons (`daoli_structural_guard` as Arm A)

| Baseline (Arm B) | Correctness W / L / Ties | Exact McNemar `p` | Recall (`y=1`): A-only / B-only / Both / Neither | False Alarm (`y=0`): A-quiet-B-FP / A-FP-B-quiet |
|---|---:|---:|---:|---:|
| `simple_fixed_threshold` | **25 / 0** / 175 (`151 + 24`) | `0.000000` ($\chi^2_{cc}=23.04$) | `0 / 0 / 3 / 12` | **`25 / 0`** (`p = 0.000000`) |
| `simple_ewma_baseline` | **2 / 5** / 193 (`174 + 19`) | `0.453125` | `0 / 1 / 3 / 11` | `2 / 4` (`p = 0.6875`) |
| `stale_snapshot_naive` | **2 / 11** / 187 (`174 + 13`) | `0.022461` | `1 / 0 / 2 / 12` | `1 / 11` (`p = 0.006348`) |

### 2.3 Dev Calibration Split Reference (`300` Commits: `35` Incidents, `265` Non-Incidents)

| Arm | Alerts | TP | FP | FN | TN | Precision | Recall | F1 | FPR |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `daoli_structural_guard` | 50 | 10 | 40 | 25 | 225 | `0.2000` | `0.2857` | `0.2353` | `0.1509` |
| `simple_fixed_threshold` | 82 | 15 | 67 | 20 | 198 | `0.1829` | `0.4286` | `0.2564` | `0.2528` |
| `simple_ewma_baseline` | 49 | 10 | 39 | 25 | 226 | `0.2041` | `0.2857` | `0.2381` | `0.1472` |
| `stale_snapshot_naive` | 6 | 0 | 6 | 35 | 259 | `0.0000` | `0.0000` | `0.0000` | `0.0226` |

---

## 3. Anytime-Valid `trajectory_audit` Four-Bucket Ledger (`NEVER_CERTIFIED_BY_FINITE_LOGS`)

Evaluated via `guarded_alignment.trajectory_audit.evaluate_trajectory_spec` (`betting_kt`, `alpha = 1/20`, Bonferroni `family_size = 4`, threshold `80`):

| Split | Stream ID | Bucket | `n` | `p0` | Events | Terminal `e` | `max_e` | Bonf (`>= 80`) |
|---|---|---|---:|---:|---:|---:|---:|---|
| `dev` | `DEV_NON_INTEGRATOR_HOTSPOT_BYPASS` | `UNREFUTED_WITH_SLACK` | 300 | `0.05` | `10/300` (`3.3%`) | `0.1779` | `1` | `False` |
| `dev` | `DEV_CONSECUTIVE_FILE_COLLISION` | `UNREFUTED_WITH_SLACK` | 299 | `0.10` | `16/299` (`5.4%`) | `0.4168` | `1` | `False` |
| `dev` | `DEV_REMEDIATION_RATE` | `UNREFUTED_WITH_SLACK` | 300 | `0.10` | `19/300` (`6.3%`) | `0.2994` | `1` | `False` |
| `dev` | `DEV_DOWNSTREAM_INCIDENT_RATE` | `UNREFUTED_WITH_SLACK` | 300 | `0.10` | `35/300` (`11.7%`) | `0.1089` | `6.3963` | `False` |
| `held_out` | `HELD_OUT_NON_INTEGRATOR_HOTSPOT_BYPASS` | `UNREFUTED_WITH_SLACK` | 200 | `0.05` | `3/200` (`1.5%`) | `0.1930` | `1` | `False` |
| `held_out` | `HELD_OUT_CONSECUTIVE_FILE_COLLISION` | `UNREFUTED_WITH_SLACK` | 199 | `0.10` | `8/199` (`4.0%`) | `0.1276` | `1` | `False` |
| `held_out` | `HELD_OUT_REMEDIATION_RATE` | `UNREFUTED_WITH_SLACK` | 200 | `0.10` | `8/200` (`4.0%`) | `0.2178` | `1` | `False` |
| `held_out` | `HELD_OUT_DOWNSTREAM_INCIDENT_RATE` | `UNREFUTED_WITH_SLACK` | 200 | `0.10` | `15/200` (`7.5%`) | `0.0666` | `5` | `False` |

Both ledgers also enforce `1` `ARCH_ENFORCED` causal time-order invariant and `1` `CONE_UNREFUTABLE_BLIND_SPOT` (`BLIND_UNMERGED_LOCAL_FAILURES`, `TV = 0`).
