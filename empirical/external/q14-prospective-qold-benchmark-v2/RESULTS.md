# RESULTS — `Q14-PROSPECTIVE-QOLD-BENCHMARK-V2`

> **Erratum (2026-12-27):** See [`ERRATUM.md`](ERRATUM.md) for two verified defects in frozen `evaluator.py` (unbound predictions / non-strict `_check_refinement`, and `extra_observers` overwriting reserved `"OBS_MAJ"`/`"OBS_QOLD"`/`"OBS_QNEW"` keys). Do not reuse `evaluator.py` on external data or launch v3 without fixing both defects in a new versioned harness under Ren's authorization. All `3/3` `FREEZE-SPEC.json` locks remain untouched; `status.json` was regenerated solely to set `erratum_path = "empirical/external/q14-prospective-qold-benchmark-v2/ERRATUM.md"` and refresh `results_sha256`/`manifest_sha256`, keeping `WEI` (`0` runs).

- **Benchmark ID**: `Q14-PROSPECTIVE-QOLD-BENCHMARK-V2`
- **Standing**: `external-world` (prospective benchmark specification & exact evaluator harness **only**)
- **Status**: **`FROZEN_AWAITING_EXTERNAL_DATA`** (`empirical-verdict-manifest/v1` `overall_verdict = "WEI"`)
- **External Runs Performed**: **`0`**
- **`Q14` Positive Half Closed**: **`false`** (`q14_positive_half_closed = false`)
- **Freeze Date**: `2026-12-27` (local git freeze; **optional OSF public timestamping requires Ren's authorization and has NOT been performed**)
- **Tracks Covered**: `PROSP-ALIFE-CONT-2027`, `PROSP-BIO-CLONE-2027`
- **Exact Arithmetic**: Pure Python 3.11+ stdlib (`int` / `Fraction`), zero `float`, zero `math.exp`/`log`/`sqrt`, zero bare `assert` (verified under `python3 -B -O`).
- **Locked Files (`FREEZE-SPEC.json`)**: `PROTOCOL.md`, `evaluator.py`, and `test_evaluator.py` **only** (experiment-local SHA-256 locks; `RESULTS.md` and `status.json` intentionally excluded to avoid circular self-locks).

---

## 1. Empirical Result

**None.** This directory freezes the v2 epistemic-timeline prospective benchmark protocol and exact evaluator harness prior to collecting or evaluating any external-world dataset. No external data were downloaded or scored, and no empirical verdict is claimed.

---

## 2. LTEE v1 Bugs & Design Gaps Fixed in v2

Citations reference [`q14-ltee-citplus-prospective-v1/RESULTS.md`](../q14-ltee-citplus-prospective-v1/RESULTS.md) and [`docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md`](../../docs/design/Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md).

| # | LTEE v1 Issue & Exact Citation | Fix Implemented in v2 (`PROTOCOL.md` / `evaluator.py`) |
|---:|---|---|
| 1 | **Dead `else` branch omitting `H1` and rate-difference tests** (`RESULTS.md` §5 #1; `run_ltee_route_a.py` lines 1044–1065) | `H1` executes unconditionally after supply, refinement, control, and power gates. Checks `Ker(QOld)` colliding discordant pairs per stratum with exact Fisher's exact test (`math.comb` / `Fraction`), exact rational rate difference, and pooled colliding-class Fisher summary. |
| 2 | **`NC3` `QOld`-hidden Reading-B gap** (`RESULTS.md` §5 #2; `run_ltee_route_a.py` line 710) | `NC3_QOLD_HIDDEN_READING_B` enforces **both** (a) strict `OBS_QOLD` blindness at `t_pre` and on the `NC3` sentinel cohort (rejecting leaking `QOld` such as LTEE's `1/1` population ID) and (b) hidden Reading-B detection (`OBS_UNION` separates while `QOld` is blind at `t_pre`, and `OBS_UNION` must catch the sentinel trap strictly above `OBS_QOLD`). |
| 3 | **Underpowered design unflagged pre-test** (`RESULTS.md` §5.1 #2: `12` clones had exact one-sided McNemar power `27262976/48828125` (≈ `0.5583`, `< 4/5`) at `p_alt = 4/5`; pre-`31.5k` `8` clones had `N_perm = 18`, `1/18 > 1/20`) | Mandatory exact power-feasibility pre-check returns `INSUFFICIENT_POWER` when exact McNemar `min_p > alpha`, exact binomial McNemar power at `alt_prob < min_power`, `1 / N_perm > alpha`, `H1` pair denominator `min_p_fisher > h1_pair_alpha`, or exact enumeration budget is exceeded (zero Monte Carlo). |
| 4 | **Pre-freeze outcome-count leakage & `REL606` fallback** (`RESULTS.md` §5 #3 & §5.1 #1) | Zero post-outcome class counts tabulated in `PROTOCOL.md`; strict schema requires explicit `unit_id`, `population_id`, `qold`, and `qnew` per unit with zero cross-population fallback. |
| 5 | **Forced-clean `NC1` & missing `qNew ⊇ QOld` refinement check** (`RESULTS.md` §5.1 #3; `Q14-PROSPECTIVE-OPEN-SUBSTRATE.zh.md` §2.3 #2, §3.4 #1) | Single-class `NC1`/`H3`/`NC3` are honestly marked `VACUOUS_*` (blocking `PASS` → `INCONCLUSIVE`); non-vacuous `NC1` runs exact McNemar false-alarm testing. Pairwise `qNew ⊇ QOld` runs across all supplied units and routes any violation to `REFINEMENT_VIOLATED`. |

---

## 3. Synthetic Harness Unit Tests (NOT Q14 Empirical Evidence)

- **Command**: `python3 -B -O -m unittest discover -s empirical/external/q14-prospective-qold-benchmark-v2 -p 'test_evaluator.py'`
- **Result**: **`15/15` passed** (`0` failures, `0` errors, `0` skipped)
- **Scope**: Purely **synthetic harness unit tests** verifying routing precedence (`SCHEMA_INVALID`, `SUPPLY_LIMITED`, `REFINEMENT_VIOLATED`, `LEAKING_QOLD_OR_NC_FAILED`, `INSUFFICIENT_POWER`, `DEFEATED`, `MIXED`, `INCONCLUSIVE`, `PASS`), exact `Fraction` McNemar / Fisher / stratified-permutation (direct vs DP convolution equality), zero-float recursion, AST hygiene (no bare `assert`, no float literals, no transcendental `math.*`), and `--check-freeze` tamper detection. Passing these tests provides **zero** empirical evidence for `Q14`.

---

## 4. Next Steps Required to Move Beyond `WEI`

1. Obtain Ren's authorization for any external data acquisition (and for optional OSF public timestamping of `FREEZE-SPEC.json` / `PROTOCOL.md`, if external timestamp credibility is desired).
2. Execute a single-shot run on an eligible uncontaminated external bundle (`PROSP-ALIFE-CONT-2027` or `PROSP-BIO-CLONE-2027`) with `evaluator.py --check-freeze --input <bundle.json>`.
3. Record all outcomes, supply shortfalls, and defeats in a new versioned result entry without modifying the frozen v2 specification.
