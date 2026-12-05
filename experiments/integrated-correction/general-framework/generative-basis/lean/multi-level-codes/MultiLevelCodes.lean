import MultiLevelCodes.Core
import MultiLevelCodes.Learning
import MultiLevelCodes.Dynamics

/-!
# Multi-Level Optimal Communication & Symbol Evolution (`MultiLevelCodes`)

3 December 2026 (Rows `MC1` + `MC2`). Umbrella root importing:
1. `MultiLevelCodes.Core` (`L1`, `0`-axiom `Init` + `Becoming.*` + `OpenOntology.Core`)
2. `MultiLevelCodes.Learning` (`L1`, `0`-axiom `Init` + `MultiLevelCodes.Core`: compositional
   understanding vs. memorization, iterated learning bottleneck, reflective symbol refinement)
3. `MultiLevelCodes.Dynamics` (`L2`, Mathlib quantitative rate, logarithmic bit separation,
   and continuous Crawford–Sobel (1982) strategic communication ceiling)

## Scope & Limitations (Rule 2 Admission Card)
- **Scope:** Formalizes multi-level code separation, compositional generalization vs. memorization under iterated-learning bottlenecks (`Core`, `Learning`), and continuous Crawford–Sobel interval partition ceilings with probed sender thresholds (`Dynamics`).
- **Limitations / What Is Not Proved:** Does not establish empirical sample-complexity bounds for finite neural architectures beyond the explicit iterated-learning and quadratic-loss Crawford–Sobel models (Rule 2), nor derive communicative honesty norms from channel capacity alone (Firewall 2).
-/
