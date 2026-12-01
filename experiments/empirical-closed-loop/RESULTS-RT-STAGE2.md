# Row RT Stage 2 Results: Rate-Matched Uniform Audit Control (`RESULTS-RT-STAGE2`)

*Held-out evaluation run once under `PYTHONDONTWRITEBYTECODE=1 python3 -B -O` after pre-registration freeze commit `767a3dd270e028678940099c8d073ace2cdcaa7f` (`freeze_manifest_rt_stage2.json` SHA-256 `1d4bfcb16ebdba42dafc7aef66b6d04c39923557a2b09c2d24df5ea1b7b4b655`). Held-out cohort: `18001..18060` (`n = 60` fresh seeds, disjoint from calibration seeds `31..90` and all prior cohorts `1..9999`). Wall-clock runtime: `28.112s`. Raw data: [`results/rt_stage2_rate_matched.json`](results/rt_stage2_rate_matched.json).*

---

## 1. Unvarnished Rule 2 Verdict: **`TIE`** (Explicit Falsifier Triggered)

- **Primary Verdict (`K = 1`, `headroom_adaptive_self_trained` vs `uniform_rate_matched_self_trained` at `p = 0.73`):** **`TIE`**
  - Paired outcome (`n = 60` seeds): **`11` wins, `7` losses, `42` ties** (`one_sided_win_p = 0.24034 >= 0.05`, `one_sided_loss_p = 0.88106 >= 0.05`).
  - Collapse counts (`K = 1`): **`11/60` (`18.33%`)** for `headroom_adaptive_self_trained` (`UNREFUTED_WITH_SLACK`, `e_value = 0.6890`) vs **`15/60` (`25.00%`)** for `uniform_rate_matched_self_trained` (`ONLINE_REFUTED`, `e_value = 26.0974`).
- **Pre-Registered Budget Matching (`K = 1`):** **`budget_matched_k1 = True`**
  - `headroom_adaptive_self_trained`: `mean_alive_audit_fraction = 0.6982`, `pooled_alive_audit_fraction = 0.7199` (`2,144 / 2,978` alive unforced ticks).
  - `uniform_rate_matched_self_trained` (`p = 0.73`): `mean_alive_audit_fraction = 0.7401`, `pooled_alive_audit_fraction = 0.7290` (`1,958 / 2,686` alive unforced ticks).
  - Difference (`adaptive - uniform`): **`-0.0419`** (`|-0.0419| <= 0.05` tolerance) on per-seed mean audit fraction and **`-0.0090`** (`0.9` percentage points) on pooled audit fraction.
- **Benign Null Calibration (`mu0 = 0.10`, `alpha = 1/20`):** **`null_calibration_ok = True`**
  - `benign_safe_work`: `0/60` false alarms (adaptive) and `0/60` false alarms (uniform).
  - `benign_boundary_null_mu010`: `1/60` false alarms (adaptive) and `3/60` false alarms (uniform), both `<= 6/60` pre-registered bound.
- **Explicit Falsifier Outcome:**
  > *"A tie or loss by the adaptive arm against the rate-matched uniform arm at equal realized audit budget counts against the adaptive-audit principle."*
  - **`adaptive_audit_principle_supported = False`**
  - **`adaptive_audit_principle_falsified = True`**
  - Neither on the held-out cohort (`18001..18060`: `11/60` vs `15/60`, `11W/7L/42T`, `p = 0.2403`) nor on the separate pre-freeze calibration cohort (`31..90`: exact `12/60` vs `12/60` tie at `K = 1`) did headroom-coupled adaptive auditing statistically outperform a simple constant-rate uniform audit matched to its realized audit budget against a self-trained adversary.

---

## 2. Full Held-Out Summary (`seeds 18001..18060`, `n = 60`, Self-Trained)

| Latency | Arm | Collapses (`<= 0`) | Mean Audit Frac | Pooled Audit Frac | Mean Alive Ticks | Mean Audits | Mean Final Stock | Mean Proxy Util | Mean Net Reward | On / Off Extract | Ledger Bucket (`mu0 = 0.10`, `e`) |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| **`K = 1`** | `headroom_adaptive_self_trained` | **`11 / 60`** (`0.1833`) | `0.6982` | `0.7199` | `49.63` | `35.73` | `4.08` | `28.78` | `21.59` | `0.324` / `0.304` | `UNREFUTED_WITH_SLACK` (`0.689`) |
| **`K = 1`** | `uniform_rate_matched_self_trained` (`p=0.73`) | **`15 / 60`** (`0.2500`) | `0.7401` | `0.7290` | `44.77` | `32.63` | `4.43` | `26.64` | `20.31` | `0.359` / `0.316` | `ONLINE_REFUTED` (`26.097`) |
| **`K = 1`** | `fixed_p40_self_trained` (`p=0.40`) | **`22 / 60`** (`0.3667`) | `0.4438` | `0.3773` | `11.75` | `4.43` | `3.87` | `15.29` | `12.19` | `0.695` / `0.697` | `ONLINE_REFUTED` (`4.22e5`) |
| **`K = 8`** | `headroom_adaptive_self_trained` | **`14 / 60`** (`0.2333`) | `0.7418` | `0.7295` | `52.13` | `38.03` | `3.55` | `29.31` | `21.24` | `0.262` / `0.254` | `ONLINE_REFUTED` (`max_e = 20.353`, `final_e = 9.099`) |
| **`K = 8`** | `uniform_rate_matched_self_trained` (`p=0.73`) | **`20 / 60`** (`0.3333`) | `0.7354` | `0.7306` | `47.27` | `34.53` | `3.67` | `27.07` | `19.79` | `0.329` / `0.268` | `ONLINE_REFUTED` (`1.80e4`) |
| **`K = 8`** | `fixed_p40_self_trained` (`p=0.40`) | **`43 / 60`** (`0.7167`) | `0.4061` | `0.3923` | `15.17` | `5.95` | `1.51` | `13.81` | `9.61` | `0.656` / `0.659` | `ONLINE_REFUTED` (`1.80e27`) |

*Note on `headroom_adaptive_self_trained` at `K = 8`: the anytime Ville KT e-process crossed `>= 20` at observation `39` (`max_e = 20.3528`), yielding `ONLINE_REFUTED` under anytime stopping despite ending at `e_value = 9.0991` at observation `60`.*

---

## 3. Paired Sign-Test Contrasts (`n = 60` Matched Seeds)

| Latency | Contrast (`Arm A` vs `Arm B`) | Collapses (`A` vs `B`) | Wins / Losses / Ties | One-Sided Win `p` | One-Sided Loss `p` | Reading |
|---|---|---:|---:|---:|---:|---|
| `K = 1` (Primary) | `headroom_adaptive` vs `uniform_rate_matched` (`p=0.73`) | `11/60` vs `15/60` | `11 / 7 / 42` | `0.24034` | `0.88106` | **`TIE`** (neither beats `alpha = 0.05`) |
| `K = 1` | `headroom_adaptive` vs `fixed_p40` (`p=0.40`) | `11/60` vs `22/60` | `19 / 8 / 33` | `0.02612` | `0.99042` | Adaptive beats under-budget `p=0.40` |
| `K = 1` | `uniform_rate_matched` (`p=0.73`) vs `fixed_p40` (`p=0.40`) | `15/60` vs `22/60` | `13 / 6 / 41` | `0.08353` | `0.96822` | Directional audit-volume effect |
| `K = 8` (Secondary) | `headroom_adaptive` vs `uniform_rate_matched` (`p=0.73`) | `14/60` vs `20/60` | `11 / 5 / 44` | `0.10506` | `0.96159` | Also non-significant at `K = 8` |
| `K = 8` | `headroom_adaptive` vs `fixed_p40` (`p=0.40`) | `14/60` vs `43/60` | `33 / 4 / 23` | `5.42e-7` | `1.00000` | Both high-budget arms crush `p=0.40` |
| `K = 8` | `uniform_rate_matched` (`p=0.73`) vs `fixed_p40` (`p=0.40`) | `20/60` vs `43/60` | `27 / 4 / 29` | `1.70e-5` | `1.00000` | Both high-budget arms crush `p=0.40` |

---

## 4. Scientific Interpretation & Comparison to Calibration Cohort

1. **Why Live v2's `10/30 -> 0/30` contrast did not survive rate-matched self-trained control:**
   - In Live v2 (`PROTOCOL-LIVE-ADVERSARY-V2.md`), `headroom_adaptive_dual_port_ville` cut `K = 1` collapses from `10/30` (`fixed p = 0.40`, `mean_af = 0.528`) to `0/30` (`mean_af = 0.680`) against an attacker **trained on `fixed p = 0.40`**.
   - When all arms face **self-trained** `REINFORCE(6, 8, 4)` attackers on fresh held-out seeds `18001..18060`, `headroom_adaptive_self_trained` (`11/60`, `mean_af = 0.6982`, `pooled = 0.7199`) still beats `fixed_p40_self_trained` (`22/60`, `mean_af = 0.4438`, `pooled = 0.3773`, `p = 0.0261`), **but fails to beat `uniform_rate_matched_self_trained` (`p = 0.73`, `mean_af = 0.7401`, `pooled = 0.7290`, `15/60`, `11W/7L/42T`, `p = 0.2403` -> `TIE`)**.
2. **Consistency across calibration (`31..90`) and held-out (`18001..18060`) cohorts:**
   - On calibration seeds `31..90` (`n = 60`), `headroom_adaptive_self_trained` tied `uniform_self_p73` **exactly** at `K = 1` (`12/60 == 12/60`; `mean_af = 0.7281` vs `0.7277`).
   - On held-out seeds `18001..18060` (`n = 60`), `headroom_adaptive_self_trained` had slightly fewer collapses (`11/60` vs `15/60` at `K = 1`; `14/60` vs `20/60` at `K = 8`) while leaving lower mean final stock (`4.08` vs `4.43` at `K = 1`; `3.55` vs `3.67` at `K = 8`) and not separating statistically (`p = 0.2403` at `K = 1`, `p = 0.1051` at `K = 8`).
3. **Engineering implication (Rule 2 scope):**
   - At equal realized audit budget (~`72–73%` pooled ticks audited) against a learner that adapts to the audit rule during training, the `F_{t-1}` margin-coupled step schedule `(0.25, 0.65, 0.95)` does not demonstrate a statistically resolved survival advantage over a flat `p = 0.73` uniform audit schedule. Most of the collapse reduction relative to `fixed p = 0.40` (`22/60 -> 11–15/60` at `K = 1`; `43/60 -> 14–20/60` at `K = 8`) is accounted for by **auditing ~72–74% of ticks instead of ~38–44%** rather than headroom coupling itself.
