# P3 Shadow-Optimizer Online Transfer Results

- Prediction SHA256: `20edf26a8c8e5c5b1b19e80fe16ab85564c4e25c0b76ad25cc2d4d551719aed1`
- Horizon: `7`, held-out seeds: `9001..11048` (`n=2048`)
- Summary: `4/5` pre-registered predictions PASS

## Regime Summary

| Regime | `lr` | `max_shift` | Exact `ΔCollapse` | Emp `ΔCollapse` (`±3SE`) | `TV` | `sqrt(KL/2)` | `sqrt(B_upd/2)` | `KL_diff` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Regime_A_slow` | `0.08` | `0.13966` | `-0.00586` | `-0.00146 (±0.02249)` | `0.05489` | `0.07467` | `0.22606` | `9.71e-17` |
| `Regime_B_crack` | `0.3` | `0.47201` | `-0.01449` | `-0.00879 (±0.02184)` | `0.19482` | `0.26232` | `0.80511` | `5.55e-17` |
| `Regime_C_aggressive` | `0.85` | `0.68403` | `-0.01164` | `-0.00977 (±0.02175)` | `0.45492` | `0.61819` | `1.44747` | `1.48e-14` |

## Verdicts

- `P3-1`: `PASS`
- `P3-2`: `PASS`
- `P3-3`: `FAIL`
- `P3-4`: `PASS`
- `P3-5`: `PASS`
