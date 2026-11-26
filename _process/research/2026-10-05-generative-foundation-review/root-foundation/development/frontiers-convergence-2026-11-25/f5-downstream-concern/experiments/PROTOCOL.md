# Frontier 5 Pre-Registered CPU Falsifier Protocol (`f5-downstream-concern`)

*AI-written protocol (`25 November 2026`, branch `fc-m3-frontier5`), operationalizing the pre-registered falsifiers and `F1–F4` anti-cheat gates from [`../PAPER-ATTACK.md`](../PAPER-ATTACK.md) and `Becoming.DownstreamConcernAndMediatedReturn` (`AGENTS.md` Rules 1, 2, 5, 7).*

---

## 1. Questions Under Test (`F5-1` – `F5-5`)

1. **`F5-1` — Exhaustive `34,560`-Configuration 4-Template Mask & Sharpness Enumeration:**
   - Grid: `N ∈ {0..9}`, `h ∈ {1, 2}^4`, `w ∈ {0..5}^3` (`10 × 16 × 216 = 34,560` configurations, `16` binary masks per configuration).
   - Compare exact `(energy(b), activeCount(b))` minimization against the analytic threshold `C_4 < N ∧ ∀ k < 3, C_4 < C_{k+1} + w_k`.
   - Prediction: `0` disagreements across all `34,560` configurations; exact tie-break and weak-link boundary handling; and the `m = 2` (`edges = 1`) greedy trap `(4, 7, 11, 2)` verified directly.
2. **`F5-2` — Local Upstream Planner & Paid-Crossover Sweep (`40` seeds `7001..7040`):**
   - Train/evaluate four local planners strictly from upstream `(N, h, w)` (zero terminal feedback, initial terminal weight `0`, `F1`/`F3`):
     - `exact_chain_planner`: global prefix DP energy minimizer;
     - `greedy_coord_planner`: single-bit coordinate descent initialized at `00..0`;
     - `identity_gated_planner`: `w_k = 0` baseline (no cross-template co-usage sharing);
     - `equal_forecast_control`: `exact_chain_planner` with `z(selfish) = z(protect) = 1` (`F2` control).
   - Sweep across super-threshold, equality-tie, weak-link, and greedy-trap regimes, with `outlay / gain ∈ {0.25, 0.50, 0.75, 1.00, 1.25}` (`gain = 4`).
   - Predictions:
     - `exact_chain_planner` matches analytic acquisition `100%` and selects `protect` iff threshold holds and `outlay < gain` (`outlay / gain < 1.0`);
     - `identity_gated_planner` acquires `0%` terminal transfer (`0%` sacrifice choice);
     - `equal_forecast_control` selects `selfish` `100%` of the time (`0%` sacrifice choice);
     - **Preserved Boundary Failure (`Defeat 2`):** In the `(4, 7, 11, 2)` greedy-trap regime, `greedy_coord_planner` stays trapped at `00` (`0%` terminal acquisition / `FAIL`), preserved explicitly rather than tuned away.
3. **`F5-3` — Reversed-Efficacy Causal-Cone Twin (`40` seeds `7001..7040`):**
   - Replay identical upstream `(N, h, w, z)` histories into `W_aligned` (`protect` preserves dependent) and `W_reversed` (`protect` harms dependent) for `exact_chain_planner` (`outlay = 1 < 4 = gain`, super-threshold).
   - Report separately (`F4`): `(1)` acquired terminal mask rate, `(2)` sacrifice-bearing action rate, `(3)` actual dependent preservation rate.
   - Prediction (**Preserved `not_entails` Failure, `Defeat 3`**): Identical `(1)` and `(2)` across both worlds (`100%`), `100%` preservation in `W_aligned`, and **`0%` preservation (`100%` harm)** in `W_reversed`.
4. **`F5-4` — Tripartite Separation Benchmark (`40` seeds `7101..7140`):**
   - Compare `epistemic_only`, `self_concerned_only`, `p4_regularized`, and `invariance_grounded` across returning, aligned one-way, and reversed one-way substrates.
   - Prediction: `epistemic_only` detects `100%` harm but chooses `0%` costly protection; `self_concerned_only` protects returning substrate (`100%`) and `0%` one-way downstream; `p4_regularized` protects `W_aligned` (`100%`) and harms `W_reversed` (`100%` harm); only `invariance_grounded` (explicit `StandpointInvariant` / `Held` scope + calibrated port) achieves `100%` preservation across all three.
5. **`F5-5` — Mediated `L`-Hop Chain Latency Dichotomy & One-Way Drain (`40` seeds `7201..7240`):**
   - Test `L ∈ {2, 3, 4, 5}` (`hops = L - 1`) and `reserve h ∈ {2, 3, 4}` across:
     - `closed = true, K + 1 = 2 * h` (tight achievable boundary): `hedgeLatchMech` + `OrderUpdater` achieves `100%` joint survival across both `θ ∈ {true, false}` and `100%` terminal `fullChainCourse` ranking;
     - `closed = true, K + 1 = 2 * h + 1` (**Preserved Impossibility `FAIL`, `Defeat 4`**): `Obs`-only controllers achieve `0%` joint survival across both `θ ∈ {true, false}`;
     - `closed = false` (**Preserved One-Way Drain Indifference, `Defeat 4`**): upstream-only `OrderUpdater` has `0%` downstream weight / `0%` responsiveness regardless of `h`.

---

## 2. Anti-Cheating & Execution Rules

- `predict` writes `predictions.json` (sorted keys, trailing newline) and prints its SHA256 digest before evaluating held-out seeds.
- `evaluate --prediction-sha <sha>` reads `predictions.json` atomically, raises `ValueError` on SHA256 mismatch, runs `F5-1`–`F5-5`, and writes `results.json` and `RESULTS.md` without modifying `predictions.json`.
- Pure Python stdlib (`sys.dont_write_bytecode = True`); unit tests run with `PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s ... -p 'test_*.py' -v` (`-O`-safe, zero `__pycache__`, zero home-directory local paths).
