# N1-03 + T1-21 + N1-04 Retrospective External Results

**Overall Verdict: `DEFEATED`**  
**Standing:** `external-world` (retrospective secondary analysis on existing public snapshot (not prospective))  
**Source snapshot:** `dep-cut-resilience-v1/data/snapshot.json` @ `2ccea2f3fb8eb0b1735c0fd4cfb50ee8e8521ee3` (SHA-256 `04ea90b89289a41fb6f76032555ebadf59ded82d2e36851b768983dbf91011ef`)  
**Pace-coupling retraction:** **RETRACTED** on this dataset.

## Gate Summary

| Gate | Result | Evidence |
| :--- | :--- | :--- |
| `G0` Data adequacy | `PASS` | `60` roots, `21` hit roots, `47` events, `13` hit advisory groups |
| `G1` N1-03 shared-dep collapse vs. `R1` | `DESCRIPTIVE_SUPPORT` | `21` hit roots collapse into `9` packages (`3/7` = `0.428571`); `44/47` (`0.936170`) events belong to multi-root groups (`10/13`) |
| `G2a` T1-21 `activity_prior_365d` vs. `Y` (rival `B2_transitive`) | `DEFEATED` | `activity` signed rho² = `0.044603` (`p = 206/2001` ≈ `0.102949`) vs. `B2_transitive` signed rho² = `0.120217` |
| `G2b` T1-21 `activity_prior_365d` vs. within-group excess lag | `DEFEATED` | All multi-root (`n=44`): signed rho² = `0.013084` (`p = 1060/2001` ≈ `0.529735`); non-informational (`n=40`): signed rho² = `0.037386` |
| `G2` Pace-coupling verdict | `RETRACTED` | `R2` + `R3` explain all `9` non-informational multi-root groups within `<= 1/10` day (max spread = `0.004761` days) |
| `G3` N1-04 crisis adaptation vs. slowdown | `SUPPLY_LIMITED` | No independent cognitive/governance `updateRate(t)` time series in snapshot |

## Rival Baseline Comparison (Exact Rationals; Decimals Display-Only)

### R1: Nominal count & size baselines vs. `Y_exposure_days`

| Predictor | `n` | Sign | Exact `signed_rho_sq` | Display Decimal | Perm. `p` |
| :--- | ---: | ---: | :--- | ---: | :--- |
| `B1_direct` | `60` | `1` | `202009369/3725179440` | `0.054228` | n/a |
| `B2_transitive` | `60` | `1` | `56243618/467852373` | `0.120217` | n/a |
| `B3_max_fanout` | `60` | `1` | `423495241/3706287384` | `0.114264` | n/a |
| `activity_prior_365d` | `60` | `1` | `55444203/1243048576` | `0.044603` | `206/2001` (`0.102949`) |

Mean `activity_prior_365d`: hit roots `169/21` (`8.047619`) vs. unhit roots `220/39` (`5.641026`).

### R2: Shared-dependency collapse (affected package)

| Package | Events | Distinct hit roots | Advisory groups |
| :--- | ---: | ---: | ---: |
| `openssl` | 15 | 5 | 3 |
| `rustls` | 10 | 5 | 2 |
| `h2` | 7 | 4 | 2 |
| `hashbrown` | 6 | 6 | 1 |
| `paste` | 4 | 4 | 1 |
| `tracing-subscriber` | 2 | 2 | 1 |
| `curve25519-dalek` | 1 | 1 | 1 |
| `shlex` | 1 | 1 | 1 |
| `zip` | 1 | 1 | 1 |

### R3: Upstream fix latency alone (per advisory group)

- Groups with zero within-group lag spread (`distinct_lags == 1`): `9/13` (`0.692308`).
- Groups with spread `<= 1/100` day: `12/13`.
- Non-informational multi-root groups max spread: `0.004761` days (`<= 1/10` threshold: `True`).
- Only informational advisory `RUSTSEC-2024-0436` (`paste`, unmaintained) shows large spread (`155.260` days for `rustls`/`tokio-rustls`/`hyper-rustls` vs. censored `784.500` days for `image`).

| Group ID | Package(s) | Info | Roots | Distinct lags | Min lag (d) | Max lag (d) | Spread (d) |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| `CVE-2024-11738` | `rustls` | `False` | 5 | 1 | 0.271340 | 0.271340 | 0.000000 |
| `CVE-2024-32650` | `rustls` | `False` | 5 | 3 | 0.136706 | 0.140709 | 0.004003 |
| `CVE-2024-58262` | `curve25519-dalek` | `False` | 1 | 1 | 0.305961 | 0.305961 | 0.000000 |
| `CVE-2024-58266` | `shlex` | `False` | 1 | 1 | 0.718924 | 0.718924 | 0.000000 |
| `CVE-2025-24898` | `openssl` | `False` | 5 | 1 | 0.253404 | 0.253404 | 0.000000 |
| `CVE-2025-29787` | `zip` | `False` | 1 | 1 | 0.230507 | 0.230507 | 0.000000 |
| `CVE-2025-58160` | `tracing-subscriber` | `False` | 2 | 1 | 0.298948 | 0.298948 | 0.000000 |
| `GHSA-4fcv-w3qc-ppgg` | `openssl` | `False` | 5 | 1 | 0.036678 | 0.036678 | 0.000000 |
| `GHSA-8r5v-vm4m-4g25` | `h2` | `False` | 4 | 2 | 0.330616 | 0.332033 | 0.001417 |
| `GHSA-q445-7m23-qrmw` | `openssl` | `False` | 5 | 1 | 0.186762 | 0.186762 | 0.000000 |
| `GHSA-q6cp-qfwq-4gcv` | `h2` | `False` | 3 | 2 | 0.252698 | 0.257459 | 0.004761 |
| `GHSA-wwq9-3cpr-mm53` | `hashbrown` | `False` | 6 | 1 | 24.277083 | 24.277083 | 0.000000 |
| `RUSTSEC-2024-0436` | `paste` | `True` | 4 | 2 | 155.259783 | 784.500000 | 629.240217 |

## Honest Limits & Why Pace-Coupling Is Retracted Here

1. **Shared dependency + upstream fix latency dominate**: `44/47` exposure events belong to multi-root shared-dependency groups, and every non-informational multi-root group has within-group clearance-time spread at most `0.004761` days across affected roots (absolute lags can still be much longer, e.g. `hashbrown` at `24.277083` days).
2. **Replay bias (no historical lockfiles)**: Cargo timestamped replay resolves upstream patches into downstream crates immediately, suppressing real-world deployment/lockfile lag variance.
3. **Proxy gap (`N1-04` = `SUPPLY_LIMITED`)**: `activity_prior_365d` counts root releases, not cognitive/governance update rate; no crisis-adaptation vs. slowdown time series exists in this dataset.
4. **Retrospective status**: secondary analysis of an existing repository snapshot (`2ccea2f3fb8eb0b1735c0fd4cfb50ee8e8521ee3`), not a prospective blind test.
