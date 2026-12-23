# N1-03 + T1-21 + N1-04 Retrospective External Analysis Protocol

Status: **retrospective secondary analysis** on existing public crates.io + OSV (RustSec / GHSA) snapshot data (`empirical/external/dep-cut-resilience-v1/data/snapshot.json`, committed at `2ccea2f3fb8eb0b1735c0fd4cfb50ee8e8521ee3`, SHA-256 `04ea90b89289a41fb6f76032555ebadf59ded82d2e36851b768983dbf91011ef`). This is **NOT** a prospective blind trial.

## Origin Questions

1. **N1-03 (Diversity vs. monoculture)**: Under common upstream shocks, does nominal system count (`n_roots`) overstate effective independent failure-mode diversity (`n_affected_pkgs`), producing simultaneous multi-root exposure?
   - Source: `archive/v1-final:sources/14-claude-code-prompts/Users-ren-repos-speculative-future.md:L291-L294`.
2. **T1-21 (Pace-vs-update gap)**: Does higher deployment tempo (`activity_prior_365d`, the only available pace proxy) yield longer exposure lag or more exposure events beyond naive size, shared dependency, and upstream fix latency?
   - Source: same archive excerpt (`L293-L294`).
3. **N1-04 (Situational pace update)**: Can real ecosystem data distinguish linear/slow institutional updating from crisis-driven update acceleration or deployment slowdown?
   - Source: `archive/v1-final:sources/14-claude-code-prompts/Users-ren-repos-zhishan.md:L885-L888`.

## Exact-Arithmetic Policy

- Zero floating-point operations: `snapshot.json` is parsed via `json.loads(..., parse_float=Fraction)`.
- All ratios, rank covariances, signed squared Spearman correlations (`signed_rho_sq = sign(cov) * cov^2 / (var_x * var_y)`), and exact Monte Carlo permutation p-values `(hits + 1) / (B + 1)` use `fractions.Fraction` and `int`.
- Zero bare `assert` statements; safe under `python3 -B -O`.
- No synthetic or fabricated data; all records trace to `data/provenance.json`.

## Pre-Registered Rival Baselines

1. **`R1_nominal_count`**: nominal root counts (`n_roots = 60`, `n_hit_roots = 21`) and static dependency size counts (`B1_direct`, `B2_transitive`) alone.
2. **`R2_shared_dep_only`**: shared affected package (`affected_pkg`) grouping alone, measuring the fraction of exposure events belonging to multi-root advisory groups (`>= 2` hit roots) and the collapse of `n_hit_roots` into `n_affected_pkgs`.
3. **`R3_fix_latency_only`**: a single constant upstream fix latency per advisory group (`group_id`). Measures how many hitting groups have strictly zero within-group lag spread (`distinct_lags == 1`) or spread `<= 1/100` day (`<= 14.4` minutes).

## Hypotheses, Gates, and Retraction Rule

- **G0 (Data adequacy)**: Require `n_roots >= 30`, `n_hit_roots >= 15`, and `n_events >= 20`.
- **G1 (N1-03 shared-dependency collapse vs. `R1_nominal_count`)**: Descriptive structural check — `n_affected_pkgs < n_hit_roots` and `shared_event_fraction >= 1/2` (events in groups hitting `>= 2` distinct roots). Note: descriptive support on replay data does **not** prove pace coupling.
- **G2 (T1-21 pace-coupling vs. rivals `R1`, `R2`, `R3`)**: Test `activity_prior_365d` against:
  - (a) root total exposure-days `Y_exposure_days` vs. rival `B2_transitive` (`R1`), requiring positive `signed_rho_sq`, `signed_rho_sq(activity) > signed_rho_sq(B2_transitive)`, and permutation `p < 1/20` (`B = 2000`, seed `20261223`);
  - (b) within-group excess lag (`lag_days - group_median_lag_days`) across multi-root advisory groups (controlling for `R2` and `R3`), requiring positive `signed_rho_sq` and permutation `p < 1/20`.
  - **Explicit retraction rule**: If `R2_shared_dep_only` + `R3_fix_latency_only` explain all non-informational multi-root lag variation (spread `<= 1/10` day across every non-informational multi-root group), OR if either G2(a) or G2(b) fails, **explicitly retract pace-coupling** on this dataset and emit overall verdict `DEFEATED`.
- **G3 (N1-04 crisis adaptation vs. slowdown separation)**: Requires time-resolved paired `(deployRate(t), updateRate(t))` observations. Because `snapshot.json` provides only static `activity_prior_365d` and replay-resolved lags (zero governance/review update-rate time series), G3 is explicitly declared `SUPPLY_LIMITED`.

## Overall Verdict Rule

- `PASS` only if G0, G1, G2(a), G2(b), and G3 all pass.
- `DEFEATED` if G0 passes and G2 fails / pace-coupling is retracted against rival baselines.
- `INCONCLUSIVE` if G0 fails.

## Development Exposure Disclosure

The author inspected the summary schema and event distributions of `dep-cut-resilience-v1/data/snapshot.json` while selecting a real verifiable repository dataset before writing this protocol. Therefore this analysis is strictly labelled **retrospective** and carries **no** prospective blind-test standing.
