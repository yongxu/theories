# WD1 fix decisions
Apply findings 2–12.
- **2:** add the n-step corollary, so that "maximizes the mean" holds over n steps as well as one. Otherwise say "one-step" wherever only `mean_max` is meant.
- **7:** add `kelly_ahead`. At `c = S` the Kelly stake is `a* = p - q`, with factors `(2p, 2q)`. For every other `a ≤ S` with `a ≠ p - q`, the Kelly stake ends strictly ahead of stake `a` on a share of courses tending to one. Prove it through `kelly`'s strict case and `typical_order` / `bet_hedging`, so that "growth" does work.
- **6:** the Reading must be limited to what is proved:
  - the all-in stake survives only on all-win courses, `p^n` of `S^n`;
  - any `a < c` survives every finite course, with no positive floor;
  - the Kelly stake holds back `2q/S`;
  - 留有余地 and the time-average against ensemble-average point (ergodicity economics) are readings.
  Do not write "ruined on almost every course" for anything but the all-in stake.
- **8:** drop the unused premises. **9:** add both walls.
