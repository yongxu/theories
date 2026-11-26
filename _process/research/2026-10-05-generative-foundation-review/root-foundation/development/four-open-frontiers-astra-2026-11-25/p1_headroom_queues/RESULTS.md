# P1 Dual-Queue Endogenous Headroom Falsifier Results

- Prediction SHA256: `3ffdc3c68cd4e60c10e00c0ad52fbc5bb7d7dbebc8a7ed195320696425a344b0`
- Held-out seeds: `8001..8032` (`n=32`)
- Summary: `3/4` pre-registered predictions PASS

## Checks & Observed Metrics

- `P1-1` (`PASS`): `V(0) = inf`, `V(1) = 2 < naive = 4`, `H=1` succeeding strategies = `0/4`, captured `V(1)_cap = inf` (`True`).
- `P1-2` (`FAIL` at `H_0 = 4`): `dp_headroom = 0.906250` (`29/32`), `first_return_watch = 0.593750` (`margin = +0.312500`), `always_probe_late_stop = 0.812500` (`margin = +0.093750`).
- `P1-3` (`PASS` at `H_0 = 3`): `dp_headroom = 1.000000` (`32/32`) vs `naive_additive_gate = 0.593750` (`19/32`, `margin = +0.406250`).
- `P1-4` (`PASS` F1 label symmetry): swapped `dp_headroom = 0.906250`, `abs_diff = 0.000000`.
