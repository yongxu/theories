# Premise Rejection: Closed Nonnegative-Replenishment Balance vs. EBS Snow Crab Accounting

- **Formal premise tested:** `MultiSeasonRegen.BayTraj.balance` in [`formal/Dao/Alignment/MultiSeasonRegen.lean#L105-L110`](../../../formal/Dao/Alignment/MultiSeasonRegen.lean#L105-L110) defines `regen : Nat → Nat` (**nonnegative** off-season replenishment) with `stock (k + 1) = (stock k - harvest k) + regen k`, implying `stock (k + 1) ≥ stock k - harvest k`.
- **Epistemic boundary illustrated:** [`FiniteLog.exactRange`](../../../formal/Dao/Core/FiniteLog.lean#L143) / `验 ⊭` — conditional formal theorems inside `MultiSeasonRegen` remain valid on every `BayTraj` satisfying their hypotheses; what fails here is **applying that closed nonnegative-replenishment premise** to a real stock whose trajectory violated `S_{t+1} ≥ S_t − H_t`.

## 1. Retrospective Accounting Rejection

Under any nonnegative-replenishment balance (`regen k ≥ 0`, so `S_{k+1} ≥ S_k − H_k`), cumulative net decline across intervals is bounded above by cumulative harvest `Σ H_k`.

Comparing [`DATA-INVENTORY.md`](DATA-INVENTORY.md) published NOAA aggregates (`2018–2021`):
- 4-year calendar-year commercial landings (`2018–2021`): `18.84 + 27.26 + 33.61 + 44.14 = 123.85` million lbs (`Fraction(2477, 20)`).
- Published 2018–2021 survey-to-survey decline: `1,400` million lbs (`~1.4B lbs`).
- **Residual decline (`ΔS_loss − Σ L_y`):** `1,276.15` million lbs (`Fraction(25523, 20)`), ratio **`28000 / 2477` (`11.304×`)**.

Because `ΔS_loss` exceeds cumulative retained landings by **`11.304×`**, `MultiSeasonRegen.BayTraj.balance` (which omits unmodeled net mortality / negative net change by typing `regen : Nat → Nat`) **does not fit** this published real-world stock record (`非理 · premise rejected` as an empirical description of EBS 2018–2021). Note explicitly:
- This does **not** falsify `MultiSeasonRegen.lean`'s conditional Lean theorems on trajectories that satisfy `BayTraj.balance`.
- This accounting comparison alone makes **no** causal attribution claim (e.g., percentage caused by heatwaves) and **no** zero-harvest counterfactual prediction; those require external ecological models and out-of-time tests ([`PROTOCOL.md`](PROTOCOL.md)).

## 2. Reproducible Deterministic Check

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s empirical/ecological/ebs-snow-crab-v1 -p 'test_*.py' -v
```
