# Scale Irreducibility Stress Lab

This lab tests the empirical predictions paired with the verified `ScaleIrreducibility` Lean package. The preregistered protocol (v1.0.0, 27 November 2026) uses held-out seeds `6001..6040`.

## What It Tests

1. **`H1` (`regime_1_greedy_lift_block`):** `Hierarchical-Headroom` (`1 ≤ oAlt true` export margin) vs `Greedy-Scale0-Opt` (`oOpt true = 0` starving depth `k+1`).
2. **`H2` (`regime_2_interface_bottleneck`):** `Full-Depth-Policy` preserving `(m + 1)^k` rate-context distinctions vs `Truncated-Prefix-Summary`.
3. **`H3` (`regime_3_coupled_pooling_vs_withdrawal`):** `Pooled-Coupler` symmetric harvest conservation vs `Withdrawn-Coupler` cascade exhaustion.
4. **`H4` (`regime_4_noisy_aliasing_wall`):** Rule 2 empirical boundary wall testing `Hierarchical-Headroom-Widened` under severe observation aliasing (`obs_noise_std = 0.95`) and off-channel stealth drain (`1.15/tick`).

## Reproducing

```sh
python3 -B -O experiments/scale-irreducibility-lab/test_scale_irreducibility_lab.py
```

Outputs live in [`results.json`](results.json) and failure-first [`RESULTS.md`](RESULTS.md).
