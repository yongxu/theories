# Grokking Coherence Ratios (`ρ_wc` vs `ρ_rms`) & `(d, f, λ)` Scaling Phase Diagram (`WM9` Lab 1 & 2)

Pre-registered local PyTorch CPU study (`LAB12-GROKKING-SCALING-v1`, `torch.set_num_threads(2)`, `-B -O` safe) pairing
[`GrokkingScaling.lean`](../integrated-correction/general-framework/generative-basis/lean/world-model-language/WorldModelLanguage/GrokkingScaling.lean)
with topic note [`ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md`](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.zh.md)
([English](../../theories/becoming/topics/ENDOGENOUS-MODELING-AND-LANGUAGE.md)).

## Overview

1. **Experiment 1 — Grokking Coherence-Ratio Trajectory & Dual Walls (`p = 17, d = 64, f = 0.50, N = 12` held-out seeds `40001..40012`):**
   - Decomposes the Gromov quadratic MLP `W_2 (W_1 x)^2` in the $\mathbb{Z}_{17}$ 1D and 2D Fourier bases, tracking `val_acc`, `||W||_F^2`, `F_conc`, signal margin `S(t)`, worst-case $L_1$ interference ratio `ρ_wc(t)`, and signed/RMS readout interference ratio `ρ_rms(t)`.
   - `H1_rms_tracks_grokking = PASS` (`11/12` grokked `>= 0.95`, mean `val_acc = 0.9695 ± 0.0165`, `corr(val_acc, ρ_rms) = -0.9711`; `ρ_rms < 1.0` at `t_cross_rms = 477.3 ± 51.8` **leads** `t_grok = 1740.9 ± 174.4` by `1263.6 ± 195.1` steps).
   - `H2_wc_vs_rms_tightness = PASS` (`11/11` grokking seeds have `ρ_rms(t_grok) = 0.5058 ± 0.0172 < 1.0` while `ρ_wc(t_grok) = 6.0785 ± 0.2283 > 1.0`, `0/12` ever hit `ρ_wc < 1.0` — proving real AdamW groks via signed/RMS cancellation).
   - `W_ZERO_WD = PASS` (`wd = 0.0`: `train_acc = 1.0000`, `val_acc = 0.0460`, `ρ_rms = 1.8340 > 1.0`) and `W_OVER_WD = PASS` (`wd = 15.0`: `train_acc = 0.0608`, `S = 0.0000`).
2. **Experiment 2 — `(d, f, λ)` Scaling Phase Diagram (`d ∈ {4, 8, 16, 32, 64} × f ∈ {0.20, 0.35, 0.50, 0.70}`, `wd = 1.0`, `N = 5` seeds `41001..41005` + `wd = 0.0` `d = 64` reference):**
   - `H3_width_scaling_phase = PASS`: at `f = 0.50`, `val_acc` jumps `0.1614 (d=4) -> 0.2290 (d=8) -> 0.9683 (d=64)` (`+0.7393`) while `μ_eff` drops `0.3668 -> 0.0570` (`d_crit = 32` at `f = 0.70`, `d_crit = 64` at `f = 0.50`), and unweighted `μ_rms` strictly obeys the $M = 32$ Welch lower bound.
   - `H4_data_fraction_flip = PASS` (`H4_acc_flip = PASS`, `H4a_gen_beats_matched_wd0_mem = PASS` `922.2/960.4 < 2194.0/2464.7`, **`H4b_gen_beats_low_f_wd1_mem = DEFEATED`** `922.24 > 628.89` confirming `N * e_0 < E_circ` below $f_c$).

## Files

- [`PROTOCOL.md`](PROTOCOL.md): Frozen pre-registered specification (`LAB12-GROKKING-SCALING-v1`).
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): SHA-256 digests and disjoint seed splits (`Dev: 101..103`, `Held-out: 40001..40012`, `41001..41005`).
- [`run_lab12.py`](run_lab12.py): PyTorch CPU runner (`torch.set_num_threads(2)`, `-B -O` safe).
- [`results.json`](results.json): Held-out telemetry & verdicts (`overall_certification = NEVER_CERTIFIED_BY_FINITE_LOGS`).
- [`RESULTS.md`](RESULTS.md): Exact tables, `PASS`/`DEFEATED` verdicts, and theory confrontation.
- [`TESTS_ENTRY.json`](TESTS_ENTRY.json): Summary ledger (`item = "WM9"`).
- [`test_lab12.py`](test_lab12.py): Fast pure-stdlib unittest suite (`-B -O -W error` safe).

## Reproduction

1. **Fast pure-stdlib freeze, schema, and hygiene check (no PyTorch required):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -B -O -W error -m unittest experiments/grokking-scaling-phase-lab/test_lab12.py -v
   ```
2. **Full PyTorch CPU re-execution (~97s, `torch.set_num_threads(2)`):**
   ```bash
   CONDA_PY="${CONDA_PY:-python3}"
   PYTHONDONTWRITEBYTECODE=1 "$CONDA_PY" -B -O experiments/grokking-scaling-phase-lab/run_lab12.py
   ```
