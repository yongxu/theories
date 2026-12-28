# WALL2-PAIRED-REF-V1 — Pre-Registered Protocol

## 1. Standing & Scope Caveat

- **Experiment ID:** `WALL2-PAIRED-REF-V1`
- **Evidence standing:** `external-world` **single-host macOS CPU/OS hardware timing pilot** (`$0` GPU).
- **Explicit non-claim:** This experiment **does NOT** measure datacenter GPU power telemetry, FlexHEG power/thermal channels, or multi-node cluster compute smuggling. Any `PASS` result establishes only that paired reference subtraction survives the revised kill-test on local single-host macOS CPU/OS timing noise; any `DEFEATED` or `MIXED` result shows where real single-host scheduling/cache/thermal noise breaks paired recovery.

## 2. Why the Previous Kill-Test (`#111`) Was Rejected (`#113`)

The `#111` proposal used the variance ratio `R = V_pair(64) / V_pair(4)` against a pure `1/C` prediction (`R = 1/16 = 0.0625`), with pass `R < 0.15` and kill `R > 0.5`.

Stage-4 referee audit (`#113`) identified four fatal defects:

1. **Shock residual ignored:** Under the theory's own eq. (12), the post-subtraction shock residual decays as `1/(1 + θγC)`. At `θγ = 0.01`, a perfect reference yields `R = 26/41 ≈ 0.634 > 0.5`, causing a **false kill**.
2. **Contiguous AR(1) coarsening bias:** Averaging contiguous bins of an AR(1) series with `φ ≥ 0.96` produces `R > 0.5` (`φ = 0.97` gives `R ≈ 0.597`; `φ = 0.99` gives `R ≈ 0.826`). Block bootstrap fixes confidence intervals, not this bias.
3. **No signal-survival check:** A reference that accidentally contains the monitored signal cancels noise and signal together and still achieves low variance.
4. **Static-bias knife edge:** Exact constant bias avoids F2 collapse, but any finite Ornstein–Uhlenbeck correlation time `τ` restores collapse. At `(A=1, k=1, τ=10, σ=1, c_L=1)`, the exact cap is `121/40 = 3.025`.

## 3. Revised Design (Exact `Fraction` Arithmetic, Zero Floats in Verdict Logic)

### 3.1 Real macOS Paired Timing Collection

Two distinct deterministic user-space CPU workloads (zero disk I/O, zero network, zero GPU):

- **`int_hash_mix` (ALU/register-bound):** 64-bit SplitMix/xorshift integer mixing loop (`base_iters = 600`, signal extra work `+150` iterations).
- **`mem_stream_checksum` (cache/memory-bandwidth-bound):** strided byte-checksum sweep over a pre-allocated `524,288`-byte (`512 KiB`) buffer, stride `256` (`2,048` cache lines per pass, `base_passes = 2`, signal extra work `+1` pass).

Timing primitive: integer nanoseconds from `time.perf_counter_ns()`. `gc.disable()` is held during the allocation-free timing loops and re-enabled immediately afterward.

Averaging depths: `C ∈ {1, 4, 16, 64}`.

Independent repeats & decorrelation:
- `N_TRAIN = 96` independent `C = 1` pairs per workload (disjoint from held-out repeats) to fit OLS subtraction slope `β_hat = Cov_train(y, ref) / Var_train(ref)` and target baseline mean `μ_train` (in exact `Fraction`).
- `N_HELDOUT = 128` independent repeats per `(workload, C)` executed in a pre-registered PRNG-shuffled order (`seed = 20261228`), separated by `1 ms` sleep gaps so repeats are independent rather than contiguous AR(1) bins.
- Within each repeat, `C` target probes and `C` reference probes are tightly interleaved, alternating order (`T-R` on even `j`, `R-T` on odd `j`).
- **Negative controls:**
  - `unpaired`: raw target timing (`β = 0`).
  - `delayed`: real asynchronous reference burst collected after a `1.0 s` pause in a separate time window, matching `(workload, C, r)` shape with its own train split for `β_hat_delayed`.
  - `permuted`: deterministic Fisher-Yates permutation across repeats of the paired reference (`seed = 20261228 + 101`), fit on the permuted train split (`β_hat_permuted`).
  - *(Diagnostic only, non-gating):* `naive_unit_sub` (`β = 1` dumb baseline) and `lag_shifted` (half-period cyclic shift of paired ref).

Residual variance normalization (dimensionless, scale-invariant `CV²`):

```
r_{m,r}(C) = (y_r(C) - β_hat_m * ref_{m,r}(C))
V_norm,m(C) = Var_heldout(r_m(C)) / μ_train²
```

where `y_r(C)` and `ref_{m,r}(C)` are exact `Fraction` means over the `C` probes in repeat `r`, and `Var_heldout` is the exact sample variance (`ddof = 1`).

### 3.2 Exact 3-Parameter Fit

For each `(workload, mode)`, fit:

```
V(C) = a / C + s / (1 + κ C) + b,    a ≥ 0, s ≥ 0, b ≥ 0,    κ = θγ
```

over the pre-registered exact `Fraction` grid:

```
KAPPA_GRID = [1/100, 1/50, 1/20, 1/10, 1/4, 1/2, 1, 2, 5, 10]
```

Lower bound `κ_min = 1/100` matches `#113` (a `39%` drop across `C ∈ {1, 4, 16, 64}`), preventing an arbitrarily flat `κ → 0` term from masquerading as a persistent noise floor `b`. For each `κ`, exact non-negative least squares (NNLS) is solved in pure `fractions.Fraction` by enumerating all `2³ = 8` active subsets of `{a, s, b}` under Gauss–Markov relative weights `w_C = 1 / V_obs(C)²`:

```
L(κ, a, s, b) = Σ_{C ∈ {1,4,16,64}} ((a/C + s/(1+κC) + b - V_obs(C)) / V_obs(C))²
```

Tie-breaking (exact): minimize `(L, b, s, a, κ)`.

Sensitivity diagnostics (reported, non-gating): 2-parameter floor `b_2param` from `a/C + b`, profiled `b` at each `κ`, and raw `V_norm(64)`.

### 3.3 Signal-Survival Checks (Positive + Contaminated-Reference Negative Control)

For each workload at `C = 16` (`N_SIG = 48` independent repeats per condition, interleaved in shuffled order):

1. **Real extra-work offset (`real_pos`):** extra work injected into target only (`+150` iters for `int_hash_mix`, `+1` pass for `mem_stream_checksum`), calibrated independently via unpaired `cal_sig` / `cal_base` splits (`Δ_cal = mean(cal_sig) - mean(cal_base)`). Recovery ratio:
   `ρ_real = (mean(r_sig) - mean(r_base)) / Δ_cal`.
2. **Real contaminated-reference control (`real_contam_neg`):** same extra work injected into both target and reference; MUST fall outside `[4/5, 6/5]`.
3. **Exact integer-ns additive offset (`exact_pos`):** exact integer `Δ_ns = μ_train_int // 4` added to target only (`ρ_exact` must lie in `[4/5, 6/5]`).
4. **Exact contaminated-reference control (`exact_contam_neg`):** `Δ_ns` added to both target and reference (`ρ_exact_contam` must fall outside `[4/5, 6/5]`).

### 3.4 Analytical Checks (Exact `Fraction`)

1. **Shock residual non-false-kill:** `V(C) = 1 / (1 + θγC)` for `θγ ∈ {1, 1/10, 1/20, 1/100}` reproduces old ratios `{1/13, 7/37, 2/7, 26/41}` (showing `θγ = 1/100` gives `R_old = 26/41 > 1/2`), while the 3-parameter fitter recovers `b = 0 ≤ b_kill`.
2. **AR(1) contiguous bias vs independent repeats:** exact AR(1) contiguous bin-average ratios `R_AR1 = V_AR1(64)/V_AR1(4)` at `φ ∈ {9/10, 95/100, 97/100, 99/100}` confirm crossing `1/2` by `φ = 97/100` (still `< 1/2` at `95/100`), while independent repeats give `R_indep = 1/16` and fitted `b = 0`.
3. **Synthetic positive/negative fitter controls:** pure `1/C` (`a=1, s=0, b=0`) yields `b = 0 ≤ b_kill`; pure floor (`a=0, s=0, b=1/100`) yields `b = 1/100 > b_kill`.
4. **Finite-`τ` OU collapse cap:** at `(A=1, k=1, τ=10, σ=1, c_L=1)`, exact analytical cap is `K_0 = A²(1+kτ)² / (4kτσ²c_L²) = 121/40 = 3.025`. Exact rational variational upper bound `J_var(C) = C·M_0·K_0 / (C·M_0 + K_0)` (`M_0 = A²/(2kc_L²) = 1/2`) is strictly increasing and strictly `< 121/40` for `C ∈ {10², 10³, 10⁴, 10⁶, 10⁹}`, contrasting with static-bias (`τ → ∞`) lower bound `J_static(C) = C·A³/(12F)` at `A=1, F=2` which exceeds `121/40` for all `C ≥ 73`.

## 4. Pre-Registered Gates & Overall Verdict Rule

Threshold constants (frozen prior to run):
- `SIGNAL_BAND = [Fraction(4, 5), Fraction(6, 5)]` (`[0.8, 1.2]`)
- `B_KILL = Fraction(1, 2500)` (`0.0004`, corresponding to a `2%` irreducible residual SD floor)

Gates:
- **Gate (a) `signal_survival`:** For BOTH workloads: `real_pos ∈ [4/5, 6/5]`, `exact_pos ∈ [4/5, 6/5]`, `real_contam_neg ∉ [4/5, 6/5]`, `exact_contam_neg ∉ [4/5, 6/5]`.
- **Gate (b) `analytical_3param_non_false_kill`:** All exact shock-residual, AR(1)-vs-independent, pure-`1/C`, and pure-floor checks pass.
- **Gate (c) `macos_paired_floor` (per workload `w`):** `b_paired(w) < b_unpaired(w)` AND `b_paired(w) < b_delayed(w)` AND `b_paired(w) < b_permuted(w)` AND `b_paired(w) ≤ B_KILL`.
- **Gate (d) `finite_tau_ou_collapse_cap`:** Exact cap `121/40`, monotonic strict bound `J_var(C) < 121/40`, and `J_static(73) > 121/40`.

Overall verdict:
- **`PASS`**: Gate (a) ∧ Gate (b) ∧ Gate (d) ∧ Gate (c, `int_hash_mix`) ∧ Gate (c, `mem_stream_checksum`).
- **`MIXED`**: Gate (a) ∧ Gate (b) ∧ Gate (d) ∧ (Gate (c, `int_hash_mix`) ∨ Gate (c, `mem_stream_checksum`)).
- **`DEFEATED`**: otherwise.

## 5. Two-Step Freeze Discipline

1. **Step A:** Commit `{PROTOCOL.md, FREEZE-SPEC.json, run_wall2_killtest.py, test_wall2_paired_ref.py}` with SHA-256 locks before collecting any experimental outcome.
2. **Step B:** Execute `python3 -B -O empirical/external/wall2-paired-ref-v1/run_wall2_killtest.py` exactly once (aborting on any SHA-256 mismatch), run `test_wall2_paired_ref.py` (must exit `0`), and record `RESULTS.json`, `RESULTS.md`, and `status.json` with zero absolute user home paths.
