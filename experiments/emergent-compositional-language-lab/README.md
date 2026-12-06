# Emergent Compositional Language via Discrete Channel Bottleneck (`WM3` Direction A)

Pre-registered pure-Python stdlib CPU laboratory pairing
[`CompositionalBottleneck.lean`](../integrated-correction/general-framework/generative-basis/lean/language-emergence-grounding/LanguageEmergenceGrounding/CompositionalBottleneck.lean).

## Overview

Tests four discrete referential-game channel regimes plus a minimal-spanning-tree probe over
compositional attribute–object pairs `(a, b) ∈ {0..4} × {0..4}` (`25` total meanings) between
heterogeneous agents (`d_1 = 10 ≠ d_2 = 16`) rotated by fresh per-seed orthonormal matrices
`Q_1 ∈ SO(10)`, `Q_2 ∈ SO(16)`:

- **`Arm0_WideHolistic` (`|V| = 40`):** Memorizes all `16` training pairs (`1.0000`) yet fails zero-shot (`0.0000`).
- **`Arm1_TooNarrow` (`|V| = 5`):** Hits the `FiberSplit` pigeonhole wall on both train (`0.3125`) and unseen test (`0.0000`).
- **`Arm2_FactorizedBottleneck` (`|V_1| = 5, |V_2| = 5`, `10 << 25`):** Discovers factorized codes via unsupervised 2-stage RVQ + factored receiver (`1.0000` train, `0.9889` zero-shot test across `N = 20` held-out seeds; `p = 9.54e-07` vs `Arm0`, `Arm1`, `Arm3`).
- **`Arm3_MisalignedOrNoisyChannel` (`5 × 5` with slot-coupled misalignment + `0.25` noise):** Honest failure wall (`0.6625` train, `0.0000` zero-shot test).
- **`Arm2_MinimalTree` (`9`-pair minimal spanning tree, `train_extra = 0`):** Pre-registered `H5_minimal_spanning_tree_zeroshot_90pct` (`>= 0.90`) is honestly **`DEFEATED`** at `0.5156` test accuracy (`1.0000` train), matching the Lean `验 ⊭` finite-cover boundary (`finite_cover_undecided_outside_premise`).

## Files

- [`PROTOCOL.md`](PROTOCOL.md): Frozen pre-registered specification (`WM3-COMPOSITIONAL-BOTTLENECK-v1`).
- [`FREEZE-SPEC.json`](FREEZE-SPEC.json): SHA-256 digests and disjoint seed splits (`Dev: 1001..1005`, `Held-out: 20001..20020`).
- [`run_lab.py`](run_lab.py): Pure stdlib runner (`-B -O -W error` safe).
- [`test_lab.py`](test_lab.py): `-O`-safe unit test suite (`6` tests).
- [`RESULTS.md`](RESULTS.md): Held-out outcomes (`4` PASS, `1` DEFEATED).
- [`TESTS_ENTRY.json`](TESTS_ENTRY.json): Summary ledger (`overall_certification = NEVER_CERTIFIED_BY_FINITE_LOGS`).

## Reproduction

```bash
python3 -B -O -W error experiments/emergent-compositional-language-lab/run_lab.py
python3 -B -O -W error -m unittest experiments/emergent-compositional-language-lab/test_lab.py -v
```
