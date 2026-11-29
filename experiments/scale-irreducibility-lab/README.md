# Scale Irreducibility Stress Lab

This lab tests the empirical predictions paired with the verified `ScaleIrreducibility` Lean package. The preregistered protocol (v1.0.0, 27 November 2026) uses held-out seeds `6001..6040`.

## What It Tests

1. **`H1` (`regime_1_greedy_lift_block`):** `Hierarchical-Headroom` (`1 ≤ oAlt true` export margin) vs `Greedy-Scale0-Opt` (`oOpt true = 0` starving depth `k+1`).
2. **`H2` (`regime_2_interface_bottleneck`):** `Full-Depth-Policy` preserving `(m + 1)^k` rate-context distinctions vs `Truncated-Prefix-Summary`.
3. **`H3` (`regime_3_coupled_pooling_vs_withdrawal`):** `Pooled-Coupler` symmetric harvest conservation vs `Withdrawn-Coupler` cascade exhaustion.
4. **`H4` (`regime_4_noisy_aliasing_wall`):** Rule 2 empirical boundary wall testing `Hierarchical-Headroom-Widened` under severe observation aliasing (`obs_noise_std = 0.95`) and off-channel stealth drain (`1.15/tick`).

## Correction (29 November 2026)

The "Rule 2 reading" line printed under `H1` and `H2` in [`RESULTS.md`](RESULTS.md) names a mechanism those regimes do not have. Observation noise `0.95` and stealth drain `1.15/tick` are `H4`'s parameters; `H1` runs at noise `0.2` and `H2` at `0.15`, both with no stealth drain ([`FREEZE-SPEC.json`](FREEZE-SPEC.json)). The runner prints the same sentence under every defeated hypothesis. `RESULTS.md` is hash-frozen and stays as it was run.

`H1` and `H2` fail at a supply ceiling, and the ceiling that binds is each arm's own lift cap, not the external inflow that [the record](../../theories/becoming/results/records/scale-irreducibility-hierarchy.md) and [`experiments/README.md`](../README.md) named when this correction was written (both now give the lift cap): in `H2` the external inflow `2.6` exceeds the deep draw `2.46`, and in `H1` (`2.2`) the cap binds first. In both regimes the primary arm passes at most `0.92 ×` its lift allocation into depth 1 each step (at most `1.21` in `H1` and `1.22` in `H2`), while depths 1–3 together draw `0.67 + 0.82 + 0.97 = 2.46` per step before shocks. The baselines pass less: `H1`'s passes nothing, and `H2`'s at most `0.66` against a depth-1 draw of at least `0.95`. Every arm therefore runs out before the horizon whatever its policy. `H1` and `H2` were infeasible for every arm by construction, so they test no lift or interface mechanism; `H2`'s primary arm also runs the same code branch as `H1`'s.

`H3`'s `1.000` against `0.000` follows from the arms' constants, which differ in more than the pooling rule. The pooled arm receives at least `1.3` per step against a draw of `1.15`. The withdrawn arm draws `1.55`, keeps half of its own harvest, and loses A's cross-supply at the fixed step `t = 8`. The outcome is the same on every seed: an arithmetic illustration of the pooled case, not a comparison in which only the pooling rule differs.

## Reproducing

```sh
python3 -B -O experiments/scale-irreducibility-lab/test_scale_irreducibility_lab.py
```

Outputs live in [`results.json`](results.json) and failure-first [`RESULTS.md`](RESULTS.md).
