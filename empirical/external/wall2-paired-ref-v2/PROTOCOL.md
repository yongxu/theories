# WALL2-PAIRED-REF-V2 — Pre-Registered Protocol

## 1. Standing & Scope Caveat

- **Experiment ID:** `WALL2-PAIRED-REF-V2`
- **Evidence standing:** `external-world` **single-host macOS CPU/OS hardware timing pilot** (`$0` GPU).
- **Explicit non-claim:** This experiment **does NOT** measure datacenter GPU power telemetry, FlexHEG power/thermal channels, or multi-node cluster compute smuggling. Results establish only whether synchronous paired reference subtraction survives the revised kill-test on local single-host macOS CPU/OS scheduling/cache/thermal timing noise.

## 2. Motivation: What Changed from V1 (`WALL2-PAIRED-REF-V1`) and Why

`WALL2-PAIRED-REF-V1` finished **`DEFEATED`** at host load `23.57`:
- Although paired subtraction lowered the 3-parameter noise floor `b` by `31%–69%` relative to `unpaired`, `delayed`, and `permuted` controls, `b` stayed `27×–36×` above `b_kill = 1/2500` (`0.014594` for `int_hash_mix`, `0.010850` for `mem_stream_checksum`).
- Training OLS slope `β_hat` at `C = 1` suffered severe **errors-in-variables attenuation**: train `r² = 0.110` (`β_hat = 0.181`) for `int_hash_mix` and `r² = 0.237` (`β_hat = 0.421`) for `mem_stream_checksum`, despite held-out `C = 64` correlation reaching `r² = 0.723` and `0.659`. That attenuation caused `exact_contam_neg` on `int_hash_mix` to sit inside `[4/5, 6/5]` (`0.819`) and contributed to `signal_survival` failure.

`WALL2-PAIRED-REF-V2` makes exactly **three** pre-registered changes while keeping all workloads, sample counts, averaging depths, `κ` grid, and all four strict kill-test gates (including `b_kill = 1/2500`) **unchanged**:

1. **Primary estimator `beta_highC`:** estimate and freeze OLS slope `β_hat` on a disjoint training split at **`C = 64`** (`N_TRAIN_HIGHC = 96` independent repeats) instead of `C = 1`. Apply that frozen `β_hat` unchanged to all held-out depths `C ∈ {1, 4, 16, 64}` and all signal-survival checks. Negative controls (`delayed`, `permuted`) and diagnostic `lag_shifted_diag` are likewise trained at `C = 64` for exact symmetry.
2. **Co-primary dumb baseline `beta_unit = 1`:** zero-fitting direct difference `Y - R`, evaluated with the exact same residual-variance normalization, 3-param fitter, and signal-survival checks side-by-side against `beta_highC`.
3. **Low-load recording protocol:** before collecting timings, check `os.getloadavg()[0]`. If `> 12`, poll every `3 s` up to a maximum wait of `45 s`. Do **not** abort or silently re-run if load remains `> 12` after `45 s`; run once and record `load_avg_before_wait`, `load_avg_start`, `load_avg_end`, `wait_elapsed_s`, and `low_load_met_at_start` verbatim in `RESULTS.json`.

*(Diagnostic only, non-gating):* `beta_c1_diag` (trained at `C = 1` on a separate `N_TRAIN_C1 = 96` split within the same run) quantifies v1-style attenuation head-to-head against `beta_highC` and `beta_unit`. `B_PRACTICAL_DIAG = 1/100` (`0.01`, `10%` residual SD floor) is reported strictly for diagnostic context and **never** substitutes for `b_kill = 1/2500`.

## 3. Experimental Design (Exact `Fraction` Arithmetic, Zero Floats in Verdict Logic)

### 3.1 Real macOS Paired Timing Collection

Two deterministic user-space CPU workloads (unchanged from v1; zero disk I/O, zero network, zero GPU):

- **`int_hash_mix` (ALU/register-bound):** 64-bit SplitMix/xorshift mixing loop (`base_iters = 600`, signal extra `+150` iters).
- **`mem_stream_checksum` (cache/memory-bandwidth-bound):** strided byte-checksum sweep over a pre-allocated `524,288`-byte (`512 KiB`) buffer, stride `256` (`2,048` cache lines/pass, `base_passes = 2`, signal extra `+1` pass).

Timing primitive: `time.perf_counter_ns()` with `gc.disable()` during allocation-free loops.

Averaging depths: `C ∈ {1, 4, 16, 64}`.

Independent splits (disjoint, pre-registered PRNG order `seed = 20261228`, `1 ms` sleep gap between repeats):
- **High-C train split (`C = 64`):** `N_TRAIN_HIGHC = 96` independent repeats per workload for `beta_highC`, `delayed`, `permuted`, `lag_shifted_diag`, and baseline mean `μ_train` (in exact `Fraction`).
- **Diagnostic C=1 train split (`C = 1`):** `N_TRAIN_C1 = 96` independent repeats per workload (diagnostic `beta_c1_diag` only; never used by `beta_highC` or any gate).
- **Held-out split:** `N_HELDOUT = 128` independent repeats per `(workload, C)`, interleaved `T-R` / `R-T` across even/odd probe index `j`.
- **Delayed reference burst:** collected after an explicit `1.0 s` pause in a separate time window, matching both the `C = 64` train split and the held-out `(workload, C, r)` shape.
- **Permuted control:** deterministic Fisher-Yates permutation across repeats (`perm_seed = 20261228 + 101`) applied to both `C = 64` train and held-out paired references.

Residual variance normalization (exact `Fraction`, sample variance `ddof = 1`):

```
r_{m,r}(C) = y_r(C) - β_hat_m * ref_{m,r}(C)
V_norm,m(C) = Var_heldout(r_m(C)) / μ_train²
```

### 3.2 Exact 3-Parameter Fit

For each `(workload, mode)`, fit:

```
V(C) = a / C + s / (1 + κ C) + b,    a ≥ 0, s ≥ 0, b ≥ 0,    κ = θγ
```

over the unchanged exact `Fraction` grid:

```
KAPPA_GRID = [1/100, 1/50, 1/20, 1/10, 1/4, 1/2, 1, 2, 5, 10]
```

Exact non-negative weighted least squares (active-subset enumeration of all `2³ = 8` subsets) in pure `fractions.Fraction`, with Gauss–Markov weights `w_C = 1 / V_obs(C)²` and exact tie-breaking `(L, b, s, a, κ)`.

### 3.3 Signal-Survival Checks (Gate a)

At `SIG_C = 16` (`N_SIG = 48` independent repeats per condition: `base`, `sig`, `both_injected`, `cal_base`, `cal_sig`, interleaved in shuffled order):

1. **`real_pos`:** extra work injected into target only; `Δ_cal = mean(cal_sig) - mean(cal_base)`; `ρ_real = (mean(r_sig) - mean(r_base)) / Δ_cal` must lie in `[4/5, 6/5]`.
2. **`real_contam_neg`:** same extra work injected into both target and reference; `ρ_real_contam` must fall **outside** `[4/5, 6/5]`.
3. **`exact_pos`:** exact integer `Δ_ns = max(1, int(μ_train) // 4)` added to held-out `C = 16` target only; `ρ_exact` must lie in `[4/5, 6/5]`.
4. **`exact_contam_neg`:** `Δ_ns` added to both target and reference; `ρ_exact_contam` must fall **outside** `[4/5, 6/5]`.

Evaluated for primary `beta_highC` (gating), co-primary dumb baseline `beta_unit = 1` (reported side-by-side), and diagnostic `beta_c1_diag`.

### 3.4 Analytical Checks (Gates b & d, unchanged from V1)

1. **Shock residual non-false-kill:** `V(C) = 1 / (1 + θγC)` for `θγ ∈ {1, 1/10, 1/20, 1/100}` yields exact old ratios `{1/13, 7/37, 2/7, 26/41}` while 3-param fit recovers `b = 0 ≤ b_kill` and `weighted_sse = 0`.
2. **AR(1) contiguous bias vs independent repeats:** exact AR(1) ratios at `φ ∈ {9/10, 19/20, 97/100, 99/100}` cross `1/2` by `φ = 97/100` (below `1/2` at `95/100`), while independent repeats give `R_indep = 1/16` and `b = 0`.
3. **Synthetic controls:** pure `1/C` yields `b = 0`; pure floor `1/100` yields `b = 1/100 > b_kill`; mixed model recovers `b = 1/1000 > b_kill` with `weighted_sse = 0`.
4. **Finite-`τ` OU collapse cap:** at `(A=1, k=1, τ=10, σ=1, c_L=1)`, exact cap `K_0 = 121/40 = 3.025`; variational bound `J_var(C)` stays strictly increasing and `< 121/40` up to `C = 10⁹`; static bias (`τ → ∞`, `A=1, F=2`) crosses `121/40` at `C = 73`.

## 4. Pre-Registered Gates & Overall Verdict Rule

Frozen threshold constants (strictly unchanged from v1):
- `SIGNAL_BAND = [Fraction(4, 5), Fraction(6, 5)]` (`[0.8, 1.2]`)
- `B_KILL = Fraction(1, 2500)` (`0.0004` `CV²`, `2%` irreducible residual SD floor)
- `B_PRACTICAL_DIAG = Fraction(1, 100)` (`0.01` `CV²`, `10%` residual SD floor — **diagnostic only, never replaces `B_KILL`**)

Gates (judged on primary estimator **`beta_highC`**):
- **Gate (a) `signal_survival`:** For BOTH workloads, `real_pos ∈ [4/5, 6/5]`, `exact_pos ∈ [4/5, 6/5]`, `real_contam_neg ∉ [4/5, 6/5]`, `exact_contam_neg ∉ [4/5, 6/5]`.
- **Gate (b) `analytical_3param_non_false_kill`:** All exact shock-residual, AR(1)-vs-independent, pure-`1/C`, pure-floor (`1/100`), and mixed recovery checks pass.
- **Gate (c) `macos_paired_floor` (per workload `w`):** `b_paired_highC(w) < b_unpaired(w)` AND `b_paired_highC(w) < b_delayed(w)` AND `b_paired_highC(w) < b_permuted(w)` AND `b_paired_highC(w) ≤ B_KILL`.
- **Gate (d) `finite_tau_ou_collapse_cap`:** Exact cap `121/40`, monotonic strict bound `J_var(C) < 121/40`, and `J_static(73) > 121/40`.

Overall verdict:
- **`PASS`**: Gate (a) ∧ Gate (b) ∧ Gate (d) ∧ Gate (c, `int_hash_mix`) ∧ Gate (c, `mem_stream_checksum`).
- **`MIXED`**: Gate (a) ∧ Gate (b) ∧ Gate (d) ∧ (Gate (c, `int_hash_mix`) ∨ Gate (c, `mem_stream_checksum`)).
- **`DEFEATED`**: otherwise.

## 5. Two-Step Freeze Discipline

1. **Step A:** Commit `{PROTOCOL.md, FREEZE-SPEC.json, run_wall2_v2.py, test_wall2_v2.py}` with SHA-256 locks before collecting any timing outcomes.
2. **Step B:** Execute `python3 -B -O empirical/external/wall2-paired-ref-v2/run_wall2_v2.py` **once** (aborts on any SHA-256 mismatch), run `test_wall2_v2.py` (must exit `0`), and record `RESULTS.json`, `RESULTS.md`, and `status.json` with zero absolute user home path literals.
