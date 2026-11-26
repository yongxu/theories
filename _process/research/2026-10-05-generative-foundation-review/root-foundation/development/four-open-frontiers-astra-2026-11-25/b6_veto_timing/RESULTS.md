# Results: B6 Fixed-Budget Paired Veto-Timing Replay

- **Prediction SHA-256:** `d15b7d4515e075bf25e9145f24e257e24c457346afc404496173625006309b86`
- **CPU Time:** `2.9114s` (`40` fresh seeds `6001..6040`, `200` exact-count stratum shams/seed)
- **Overall Pre-Registered Verdict:** `MIXED / FAILED`

| Arm | Mean Vetoes | Mean TPR | Mean Sham TPR | Mean `Δ_detect` (95% CI) | Wins/Losses/Ties | Sign `p` | Healthy FPR | Comparable Seeds |
|---|---:|---:|---:|---:|---|---:|---:|---:|
| `true_anchor` (`alias=0.0`) | `12.3` | `0.2929` | `0.2892` | `+0.0036` (`[+0.0013, +0.0060]`) | `10/0/30` | `1.953e-03` | `0.0000` | `10/40` |
| `aliased_anchor` (`alias=1.0`) | `12.18` | `0.2899` | `0.2885` | `+0.0013` (`[+0.0004, +0.0023]`) | `7/0/33` | `1.562e-02` | `0.0000` | `7/40` |
| **Paired Diff (`true - aliased`)** | — | — | — | `+0.0023` (`[+0.0005, +0.0041]`) | `9/1/30` | `2.148e-02` | — | — |

## Pre-Registered Verdicts
- `B6-1` (`true_anchor` `Δ_detect > 0.05`, `p < 0.01`): `FAIL`
- `B6-2` (`aliased_anchor` `|Δ_detect| < 0.03`): `PASS`
- `B6-3` (`true > aliased` paired `Δ_detect > 0.05`, `p < 0.01`): `FAIL`
