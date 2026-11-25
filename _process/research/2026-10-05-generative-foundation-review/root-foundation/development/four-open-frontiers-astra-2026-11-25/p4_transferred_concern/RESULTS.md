# P4 Transferred Concern Chain Falsifier Results

- Prediction SHA256: `fba251e2b5e3d6266860db4a3a2dbe546ea5fa8d97ffddfe582b6a64a8ab9764`
- Held-out seeds: `12001..12032` (`n=32`)
- Summary: `5/5` pre-registered predictions PASS

## Checks & Observed Metrics

- `P4-1` (`PASS`): `34,560` settings -> `0` disagreements (`strict_pos = 498`, `energy_ties = 1631`).
- `P4-2` (`PASS`): `21` greedy-trap cases -> `exact_dp = 1.0000` vs `greedy_1flip = 0.0000`.
- `P4-3` (`PASS`): `dp(c=0.5) = 1.0000`, `dp(c=1.5) = 0.0000`, `dp(swap) = 1.0000`, `dp(eq_z) = 0.0000`, `greedy(c=0.5) = 0.0312`, `identity_gated(c=0.5) = 0.0000`.
- `P4-4` (`PASS` causal twin): `abs_diff = 0.0000`, `good_preserve = 1.0000` -> `reversed_preserve = 0.0000`.
- `P4-5` (`PASS`): `weak_link_acq = 0.0000`, `equality_tie_acq = 0.0000`.
