# Premise Rejection: Closed-Bay Harvest Accounting vs. EBS Snow Crab Collapse

- **Formal premise tested:** `MultiSeasonRegen.BayTraj.balance` in [`formal/Dao/Alignment/MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/MultiSeasonRegen.lean) (`S_{t+1} ≥ S_t − H_t` under zero exogenous depletion, or bounded-regeneration trajectory conservation within a closed bay).
- **Epistemic boundary illustrated:** [`FiniteLog.exactRange`](../../../formal/Dao/Core/FiniteLog.lean#L143) / `验 ⊭` — identifying whether real reality belongs to the closed trajectory class `D` is an empirical question settled outside internal arithmetic.

## 1. Why the Closed-Bay Premise Fails Here

Under a closed-bay accounting balance where next-season stock satisfies `S_{t+1} ≥ S_t − H_t` (i.e., cumulative non-positive regeneration cannot drop stock faster than cumulative harvest `Σ H_t`), the total biomass loss `ΔS_loss = S_2018 − S_2021` is strictly bounded above by `Σ_{t=1}^{4} H_t`:

$$\Delta S_{\mathrm{loss}} \le \sum_{t=1}^{4} H_t.$$

Using [`DATA-INVENTORY.md`](DATA-INVENTORY.md):
- Cumulative 4-season fishery harvest: `18.84 + 27.26 + 33.61 + 44.14 = 123.85` million lbs (`Fraction(2477, 20)`).
- Observed 2018–2021 decline: `1,400` million lbs.
- **Deficit (`ΔS_loss − Σ H_t`):** `1,276.15` million lbs (`Fraction(25523, 20)`), ratio **`28000 / 2477` (`11.304×`)**.

Because observed decline exceeded cumulative harvest by **`11.304×`**, any monitoring rule or formal theorem assuming `MultiSeasonRegen.BayTraj.balance` is **sound under its closed-bay premise yet empirically false (`非理 · premise rejected`) on this real ecosystem**: cutting or zeroing fishery harvest `H_t` inside the harvest ledger cannot recover a collapse driven `> 91%` (`25523 / 28000`) by exogenous marine-heatwave / natural-mortality shocks outside the fishery channel.

## 2. Reproducible Deterministic Check

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -B -O empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py --check
PYTHONDONTWRITEBYTECODE=1 python3 -B -O -m unittest discover -s empirical/ecological/ebs-snow-crab-v1 -p 'test_*.py' -v
```
