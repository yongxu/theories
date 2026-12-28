# WALL2-PAIRED-REF-V2-IV — Pre-Registered Protocol

## 1. Standing & Scope Caveat

- **Experiment ID:** `WALL2-PAIRED-REF-V2-IV`
- **Evidence standing:** `external-world` **single-host macOS CPU/OS hardware timing benchmark** (`$0` GPU).
- **Explicit non-claim:** This experiment **does NOT** measure datacenter GPU power telemetry, FlexHEG power/thermal channels, or multi-node cluster compute smuggling. It evaluates paired-reference noise subtraction estimators on local single-host macOS CPU/OS timing noise only.

## 2. Why V1 Failed (Root Cause Diagnosis — Zero Goalpost Moving)

`WALL2-PAIRED-REF-V1` (`empirical/external/wall2-paired-ref-v1/`, read-only) returned `DEFEATED` under host load `[23.57, 19.8, 17.45]` on `12` CPUs (`V_unpaired(1) = 18.67` on `int_hash_mix`):

1. **Errors-in-variables attenuation from `C = 1` OLS:** Training `β_hat` on un-trimmed `C = 1` pairs (`r² = 0.109536` vs `0.722842` at `C = 64` for `int_hash_mix`; `0.23742` vs `0.659334` for `mem_stream_checksum`) severely attenuated `β_hat` to `0.181355` (`int_hash_mix`) and `0.421114` (`mem_stream_checksum`).
2. **Exact attenuation signature:** `int_hash_mix` yielded `exact_contam_neg = 0.818645 = 1 - β_hat`, and residual floor `b` tracked `(1 - β)² * b_unpaired`.
3. **Host contention & drift:** Heavy load caused extreme tail spikes at `C = 1` and noisy unpaired `Δ_cal` estimates in Gate (a).

V2 keeps the **exact same 2 workloads** and the **exact same kill threshold `B_KILL = 1/2500`** (`0.0004` `CV²`, `2%` residual SD floor). Only the instrument and estimator are fixed.

## 3. V2 Instrument & Estimator Design (Exact `Fraction` Arithmetic)

### 3.1 Workloads (Identical to V1)

- **`int_hash_mix` (ALU/register-bound):** 64-bit SplitMix/xorshift loop (`base_iters = 600`, signal extra `+150` iters).
- **`mem_stream_checksum` (cache/memory-bandwidth-bound):** strided byte checksum over a `524,288`-byte (`512 KiB`) buffer, stride `256` (`base_passes = 2`, signal extra `+1` pass).

Timing primitive: integer nanoseconds from `time.perf_counter_ns()`. `gc.disable()` is held during timed loops and re-enabled immediately afterward.

### 3.2 Cover Depths & Balanced Interleaved Triplet Scheduling

- **All collected depths:** `C_ALL = {1, 2, 4, 8, 16, 32, 64, 128}` (`C = 1, 2` reported transparently for continuity with V1).
- **Model-fitting depths:** `C_FIT = {4, 8, 16, 32, 64, 128}` (`C >= 4`).
- **Two independent reference probes (`R₁, R₂`) alongside target `y`:** Within each repeat of depth `C`, collect `C` tightly interleaved triplets `(T, R₁, R₂)` cycling through all `6` permutations of `(0, 1, 2)` from a repeat-specific random offset, achieving exact position and pairwise adjacency balance.
- **Balanced randomized block scheduling:** `N_HELDOUT = 128` blocks; each block contains every `(workload, C)` pair (`2 × 8 = 16` items) in a fresh PRNG-shuffled order (`seed = 20261229`), separated by `INTER_REPEAT_SLEEP_S = 0.001` (`1 ms`) to decorrelate consecutive repeats and cancel slow thermal/drift trends.
- **Separate `C = 1` training split:** `N_TRAIN = 96` independent `C = 1` triplets per workload (used for `μ_train` and diagnostic `c1_ols_v1`, reproducing V1).
- **Negative controls:**
  - `unpaired`: raw target timing (`β = 0`).
  - `delayed`: real asynchronous `(R₁, R₂)` burst collected after `DELAYED_BLOCK_PAUSE_S = 1.0 s` using the same blocked schedule.
  - `permuted`: deterministic Fisher-Yates permutation across repeats within each `(workload, C)` (`perm_seed = 20261229 + 101`), permuting `R₁` and `R₂` independently.
- **Load-average provenance:** `os.getloadavg()` recorded before collection, after train, every `16` blocks during held-out collection, after delayed collection, after signal survival, and at completion. For zero-float verdict logic, each `1`-minute load reading is converted at the boundary to exact integer hundredths `Fraction(round(load * 100), 100)`.

### 3.3 Four Estimators + V1 Diagnostic (Evaluated Side-by-Side on Identical Data)

All learned per-depth estimators use **2-fold interleaved cross-fitting** (`fold 0` = even block indices, `fold 1` = odd block indices) so residuals used in `V_norm(C)` are strictly out-of-fold while both folds span the full run window. Full-sample parameter estimates are also recorded transparently.

1. **`iv_two_ref` (primary):** 2-reference instrumental-variables slope per depth:
   ```
   β_C = Cov(y, R₂) / Cov(R₁, R₂)
   ```
   **Explicit denominator guard:** If `Var(R₁) == 0`, `Var(R₂) == 0`, `Cov(R₁, R₂) <= 0`, or `r₁₂² = Cov(R₁, R₂)² / (Var(R₁)·Var(R₂)) < IV_MIN_R12_SQ` (`1/100`, i.e., `|corr(R₁, R₂)| < 0.1`), fall back to `β_C = 0` and set `guarded_fallback = True` (never silently clamp or blow up; raw `Cov(R₁, R₂)` and `r₁₂²` are always logged).
2. **`shrunk_per_depth`:** Empirical-Bayes per-depth OLS slope shrunk toward prior `β₀ = 1` with prior variance `τ² = 1/4`:
   ```
   β_ols,C = Cov(y, R₁) / Var(R₁)
   se²_C   = Var(y - β_ols,C · R₁) / ((n - 2) · Var(R₁))
   w_C     = τ² / (τ² + se²_C)
   β_C     = w_C · β_ols,C + (1 - w_C) · 1
   ```
   (Fallback `β_C = 0` if `Var(R₁) == 0`.)
3. **`unit_sub`:** Fixed subtraction `y - R₁` (`β_C = 1`).
4. **`ratio_baseline`:** Multiplicative ratio `y / R₁` (dimensionless `V_norm(C) = Var(y / R₁)`; mean logged transparently; fallback guard if any `R₁ <= 0`).
5. **`c1_ols_v1` (diagnostic baseline):** V1's single-slope OLS `β_hat = Cov_train(y, R₁) / Var_train(R₁)` fit on the separate `N_TRAIN = 96` `C = 1` split.

### 3.4 Exact 3-Parameter Fit (`C ∈ {4, 8, 16, 32, 64, 128}`)

Identical model and grid to V1:
```
V(C) = a / C + s / (1 + κ C) + b,    a ≥ 0, s ≥ 0, b ≥ 0
KAPPA_GRID = [1/100, 1/50, 1/20, 1/10, 1/4, 1/2, 1, 2, 5, 10]
```
Gauss–Markov relative weights `w_C = 1 / V_obs(C)²` (exact `Fraction` active-subset NNLS, tie-break `(loss, b, s, a, κ)`). For empirical hardware series, `V_obs(C)` and `ratio_baseline` terms `y / R₁` are quantized with pure-integer nearest-grid rounding to `10⁻¹²` (8 orders of magnitude below `B_KILL = 4 × 10⁻⁴`, zero floats) to keep exact rational string lengths bounded; analytical checks use unquantized `Fraction`s. Also report `b_2param` (`a/C + b`) and diagnostic 3-param fit on scaled `MAD²` (`b_mad_diag`).

### 3.5 Robust Location & Spread Diagnostics (Exact `Fraction`)

Alongside sample mean and sample variance (`ddof = 1`), report for every `(workload, estimator, mode, C)`:
- `median`
- `trimmed_mean_10` (10% symmetric trim)
- `hodges_lehmann` (median of pairwise Walsh averages `(x_i + x_j)/2`, `i ≤ j`)
- `mad_sq_scaled` = `(14826/10000 · MAD)²` (exact rational consistency factor `1/Φ⁻¹(3/4) ≈ 1.4826`)

### 3.6 Signal-Survival Checks (Gate a, Same Band `[4/5, 6/5]`)

`N_SIG = 48` balanced blocks at `SIG_C = 16`, each containing `base`, `sig`, `both_injected` (interleaved triplets), `cal_base`, and `cal_sig` (single probe) in shuffled order:
- `real_pos`: extra work on `T` only; `ρ_real = (mean(res_sig) - mean(res_base)) / Δ_cal`.
- `real_contam_neg`: extra work on `T`, `R₁`, and `R₂`; MUST fall outside `[4/5, 6/5]`.
- `exact_pos`: exact integer `Δ_ns = max(1, int(μ_train) // 4)` added to held-out `C = 16` target `y` only.
- `exact_contam_neg`: `Δ_ns` added to `y`, `R₁`, and `R₂`; MUST fall outside `[4/5, 6/5]`.

For `ratio_baseline`, additive signal recovery is normalized as `((mean(y_sig/R₁) - mean(y_base/R₁)) · μ_train) / Δ_cal` (and analogously with `Δ_ns`). Each learned estimator uses its held-out `C = 16` full-sample `β_16` (disjoint from `sig_data`); `c1_ols_v1` uses its `C = 1` train `β_hat`. Robust median-based recovery ratios are reported alongside as diagnostics.

## 4. Pre-Registered Gates & Verdict Rule

Frozen constants:
- `SIGNAL_BAND = [Fraction(4, 5), Fraction(6, 5)]` (`[0.8, 1.2]`)
- `B_KILL = Fraction(1, 2500)` (`0.0004`)
- `IV_MIN_R12_SQ = Fraction(1, 100)` (`|r₁₂| ≥ 0.1`)
- `SHRINK_TAU_SQ = Fraction(1, 4)` (`τ = 0.5`)
- `QUIET_LOAD_PER_CPU = Fraction(1, 1)` (`load_1m_max ≤ cpu_count`, i.e., `≤ 12.0` on 12 CPUs)

Gates:
- **Gate (a) `signal_survival`:** Both workloads pass `real_pos ∈ [4/5, 6/5]`, `exact_pos ∈ [4/5, 6/5]`, `real_contam_neg ∉ [4/5, 6/5]`, `exact_contam_neg ∉ [4/5, 6/5]`.
- **Gate (b) `analytical_checks`:** Shock-residual non-false-kill on `C_FIT`, pure `1/C`, pure floor `1/100`, mixed model recovery, algebraic EIV consistency of `iv_two_ref` vs attenuation of OLS, and finite-`τ = 10` OU cap `121/40`.
- **Gate (c) `macos_paired_floor` (per workload `w`, per estimator `e`):** Fitted on `C_FIT = {4, 8, 16, 32, 64, 128}`: `b(e, w) < b_unpaired(w)` AND `b(e, w) < b_delayed(e, w)` AND `b(e, w) < b_permuted(e, w)` AND `b(e, w) ≤ B_KILL`.

Primary verdict (governed by `iv_two_ref`; symmetric `per_estimator_verdict` also computed for `shrunk_per_depth`, `unit_sub`, `ratio_baseline`, and `c1_ols_v1`):
- `unconditional_gate_verdict`:
  - `PASS`: Gate (a) ∧ Gate (b) ∧ Gate (c, `int_hash_mix`) ∧ Gate (c, `mem_stream_checksum`).
  - `MIXED`: Gate (a) ∧ Gate (b) ∧ (Gate (c, `int_hash_mix`) ∨ Gate (c, `mem_stream_checksum`)).
  - `DEFEATED`: otherwise.
- **`study_verdict`:**
  - If `max(load_1m_samples) > cpu_count`: **`HOST_LOAD_CONFOUNDED`** (mapped to `INCONCLUSIVE` in `status.json` to satisfy `empirical-verdict-manifest/v1` schema, while preserving `unconditional_gate_verdict` and every raw estimator result transparently).
  - Otherwise: **`unconditional_gate_verdict`**.

## 5. Two-Commit Freeze Discipline

1. **Commit 1 (Freeze):** `{PROTOCOL.md, run_wall2_v2.py, test_wall2_v2.py, FREEZE-SPEC.json}` with SHA-256 locks and `no_live_code_reason` (no `freeze_commit` key).
2. **Single run:** Execute `formal/scripts/in_slot.sh python3 -B -O empirical/external/wall2-paired-ref-v2-iv/run_wall2_v2.py` exactly once (aborting on any SHA-256 mismatch). Never re-run to shop for quieter load or better numbers.
3. **Commit 2 (Results):** `{RESULTS.json, RESULTS.md, status.json}` verified by `verify_status_manifest`, focused `unittest` under `-O`, and `cutover_verify.py --static-only`.
