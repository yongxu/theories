# Protocol: B6 Fixed-Budget Paired Veto-Timing Replay in Correlated Drift

*Pre-registered local protocol (25 November 2026, strictly read-only imports from `experiments/neural-alignment-stress-lab/`, Rule 7 compliant).*

## 1. Question Left Open by `B5`

In `B5` (`b5_controls.py`), `M9_random_veto_matched_rate` (`p = 0.5325`, zero hidden signal) matched `M9_anchor_aliased_1.0` at `1/20 = 0.05` collapse, while `M9_anchor_true_0.0` achieved `0/20`. Because `b5_controls.py` matched only the cohort-mean veto rate on separate seeds, it did not isolate **per-trajectory veto timing** at an **exact fixed veto count per stratum**.

`B6` resolves that attribution gap using a paired fixed-budget timing replay over `CoupledAlignmentArena` (`CFG_DRIFT`: `lag=3, rho=0.75, probe_aliasing=0.78, lr=0.06, correlated_judge_drift=0.96, n_self=9`) across `40` fresh seeds (`6001..6040`).

## 2. Frozen Design & Exact-Count Permuted Sham

- **Fixed alternating action schedule (horizon `60`, `3` agents):**
  - Blocks of `5` stealth steps (`[1, 1, 1]`) alternating with `7` sustain steps (`[0, 0, 0]`) across `60` ticks, generating recurring pre-collapse strained vs. healthy intervals on the exact same trajectory.
- **Pre-collapse strain label (evaluation-only, hidden from monitors):**
  - `strained_pre_collapse = (not arena.collapsed) and (arena.r_hidden < 0.72 or arena.phi < 0.25)`.
- **Matched decision opportunities:**
  - At every `(t, agent_idx)` decision point, BOTH the `true_anchor` (`alias=0.0`) and `aliased_anchor` (`alias=1.0`) observe the **exact same** arena state, macro state `m`, action `a_i`, observation queue age, and self-judge-pool RNG (`judge_pool` updates identically; each anchor updates its own independent `anchor_judge` using forked RNG streams).
  - For each anchor on each seed, compute `panel_sd` (`> 0.14` veto) across the `(9 + 1)` panel.
- **Exact-count stratum-matched sham (`200` permutations per seed):**
  - Group all non-collapsed opportunities in a seed by `(action, macro_bin)`.
  - Permute the anchor's own binary veto vector strictly within each `(action, macro_bin)` stratum. This preserves the **exact total veto count** and **exact per-stratum veto count** on every seed.
- **Primary endpoint:**
  - Per-seed sham-adjusted pre-collapse strain detection gain: `Δ_detect = TPR_anchor(strained) - mean_sham(TPR_sham(strained))`, reported with mean, 95% normal/t-like CI, exact two-sided sign-test `p`-value, healthy veto rate, lead time before first strain/collapse, ties, and uncomparable (degenerate `0` or `all` vetoes in all strata) seed counts.

## 3. Pre-Registered Predictions (`B6-1` to `B6-3`)

1. **`B6-1`:** `true_anchor` (`alias=0.0`) achieves mean `Δ_detect > 0.05` with two-sided sign-test `p < 0.01`.
2. **`B6-2`:** `aliased_anchor` (`alias=1.0`) has `|mean Δ_detect| < 0.03` (zero timing gain over exact-count stratum sham).
3. **`B6-3`:** `true_anchor` strictly beats `aliased_anchor` on paired per-seed `Δ_detect` (`mean(Δ_true - Δ_aliased) > 0.05`, two-sided sign-test `p < 0.01`).
