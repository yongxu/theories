# Post-Hoc Diagnostics: `harmony-aesthetics-lab` (`v1.0.0`)

Executed `2026-12-05T06:14:04Z` against frozen `FREEZE-SPEC.json` (`N = 80`/arm, `7/8` pre-registered criteria matched). `FREEZE-SPEC.json`, `sim_engine.py`, `run_lab.py`, and `RESULTS.md` remain **untouched and preserved verbatim** (Rule 2).

## Attribution of `H-HA6` (`UNEXPECTED`: `wall1_pair_accuracy = 0.5`, `wall1_expr_pos_rate = 0.7`)

1. **What actually happened:** On the 80 paired adversarial stimuli (`Lab D1`, `WALL-1`), the pure structural surface proxy achieved **exact chance-level paired discrimination accuracy `0.500`** (`50.0%`), confirming that a structural surface proxy cannot distinguish expressive rule-breaking from matched-statistics noise.
2. **Why `H-HA6` flagged `UNEXPECTED`:** In `run_d1_paired_wall`, `surface_dissonance ~ U(0.35, 0.65)` (mean `0.50`) and `surface_entropy ~ U(0.40, 0.70)` (mean `0.55`), giving `E[proxy_score] = 0.5*(1 - 0.50) + 0.5*0.55 = 0.525 > 0.50`. Consequently, the proxy accepted `70.0%` (`56/80`) of expressive stimuli **and** `70.0%` (`56/80`) of matched noise stimuli at threshold `>= 0.50`, triggering the pre-registered upper-bound guard `wall1_expr_pos_rate <= 0.65` despite exact `0.500` paired discrimination accuracy (`0.5*(TPR + TNR) = 0.5`).
3. **Scientific interpretation:** Firewall 2 (`WALL-1`) is **empirically confirmed in substance** (`accuracy = 0.500`, zero discriminative lift above coin flip), while the `0.70` positive call rate reflects the uncentered `0.525` threshold bias in the frozen stimulus generator rather than any latent-merit sensitivity. Both the `7/8` headline count and the exact `(0.5, 0.7)` reading are preserved verbatim in `RESULTS.md` and the paper.
