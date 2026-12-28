# TRACK4A-LONGITUDINAL-V1 Erratum (2026-12-28)

> **Frozen artifacts untouched:** `RESULTS.md`, `results/summary.json`, `status.json`, `FREEZE-SPEC.json`, `PROTOCOL.md`, and `run_track4a.py` are unchanged and remain locked at Frozen Commit 1 (`d352b34958193964557e0117408da39635ab2682`). This erratum narrows interpretation after read-only forensic auditing (`t4a-diag` / `skeptic-s4`) and records a hard stop on IETF Datatracker.

## Summary Verdict Narrowing

The frozen single-shot verdict string remains `MIXED` (`G0–G5=True, G6=False`), **but `G1–G5 PASS` must NOT be cited as partial evidence for an exponential-vs-linear overload scaling law.** On held-out quarters (`2023Q1–2026Q2`, `n=14`), `M_cap_ratio` performs **worse than the held-out sample mean** on both cohorts (`R²_oos ≈ -0.38`) and **worse than the constant forecast `B0_train_last` (`17/41`)** on SSE on both cohorts.

## Forensic Findings

1. **Negative out-of-sample `R²` on both cohorts (exact-rational verification from `results/summary.json`):**
   - **Primary 3-team cohort (`genart`, `secdir`, `opsdir`; `n_train=32, n_heldout=14`):** `TSS = 0.029097`, `M_cap_ratio` `SSE = 0.040237`, **`R²_oos = -0.3829`** (`-0.382868`).
   - **Secondary 8-team cohort (`n_train=20, n_heldout=14`):** `TSS = 0.018933`, `M_cap_ratio` `SSE = 0.026256`, **`R²_oos = -0.3868`** (`-0.386782`).
   - For reference, all pre-registered baselines also had negative `R²_oos` (`B0_persistence`: `-0.5167` / `-1.0831`; `B1_inflow_only`: `-0.7270` / `-0.5816`; `B2_linear_time_trend`: `-8.7841` / `-2.3512`).

2. **Constant baselines beat `M_cap_ratio`; `G2` (`Y_{t-1}`) was handicapped by low autocorrelation:**
   - Primary 3-team: `descriptive_B0_train_last` (`17/41`) `SSE = 0.038324` (`R²_oos = -0.3171`) **<** `M_cap_ratio` `0.040237`.
   - Secondary 8-team: both `descriptive_B0_train_last` (`SSE = 0.021626`, `R²_oos = -0.1422`) and `descriptive_B0_train_mean` (`SSE = 0.024006`, `R²_oos = -0.2679`) **<** `M_cap_ratio` `0.026256`.
   - `G2_beats_B0` used persistence `Y_{t-1}`, which is inflated toward `2(1 - r_1) Var(Y)` under low held-out lag-1 autocorrelation (`ac1(Y_heldout) = +0.214` primary, `-0.050` secondary).

3. **Regime mismatch (not exponential overload):**
   - Request inflow `K_t` **declined** across the full modeled span: linear slope **`-2.34/q`** (`-2.3376/q`) primary and **`-1.38/q`** (`-1.3838/q`) secondary.
   - Reviewer utilization stayed low (`< 0.8` review assignments/month/reviewer) and the policy SLA window stayed steady at `14/1` days across `2016–2026` (`13/1` in `2015`). This is a stationary, low-load, self-regulated queue — outside the regime of the scaling-wall theorems in [`paper-zh.md`](../../../docs/papers/exponential-awareness-vs-linear-capacity/paper-zh.md).

4. **Unadjusted workflow transitions & cross-team heterogeneity:**
   - **`2016-10` migration step-change:** `review_requests.jsonl` `no-review-version` jumped from `0–1/yr` (2015 through 2016-09) to `201–344/yr` from `2016-10` onward, accounting for the `assignments_per_request` shift (`0.99/0.94 → 0.72–0.79`) and inflating `2015–2016` `Y_t` (which also drove `B2_linear_time_trend` down steeply).
   - **`2020–2023` `opsdir` `overtaken→withdrawn` surge:** `294/331` (`88.8%`) of `opsdir` withdrawn assignments in `2020–2023` had parent `rr.state == 'overtaken'`, shrinking `opsdir`'s share of pooled `evaluable_n` (`28.3% → 19.7% → 29.2%`) and shifting the pooled breach rate compositionally.
   - **Opposite-signed held-out team correlations:** `genart` `corr(X, Y) = +0.017`, `secdir = -0.576`, `opsdir = +0.679`. Pooling masks opposite-signed team dynamics.

5. **Severe sign-test underpowering (`G6_sign_test`):**
   - At `n = 14`, one-sided exact binomial significance (`p ≤ 1/20`) requires `≥ 11/14` strict wins (`p = 235/8192 = 470/16384 ≈ 0.028687`; `10/14` gives `1471/16384 ≈ 0.089783`).
   - At true per-quarter win probability `p_win = 0.75`, statistical power is only **`52.1%`** (`0.521340`).

## Disposition: HARD STOP on IETF Datatracker

- **Do NOT re-run or tune regressors on this `46`-quarter IETF Datatracker snapshot.**
- Re-opening an external longitudinal test requires a different corpus that genuinely exhibits **high utilization and growing inflow**, stable numeric reviewer IDs, step-change-free workflow logging, and pre-registered constant baselines (`B0_train_last` / `B0_train_mean`) plus per-team gates.
- External-world positive alignment intervention records remain `0`.
