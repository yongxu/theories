# Post-Hoc Scaling & Attribution Diagnostics (`CB2`, Non-Pre-Registered)

> **Scope Note:** All tables below are **non-pre-registered post-hoc diagnostics** executed on completely disjoint post-hoc seed blocks (`91101..91140`, `91201..91240`, `91301..91380`) to map scaling walls, finite-budget sensitivity, and structural attribution. **Zero frozen files** (`FREEZE-SPEC.json`, `PROTOCOL.md`, `sim_engine.py`, `run_lab.py`, `test_computational_arrow_lab.py`, `results.json`, `daoli_audit.json`, `RESULTS.md`) were modified.

## 1. Suite C1 — Variable-Count Scaling, Budget Sensitivity & Non-XOR Attribution (`N = 40`, Seeds `91101..91140`)

### 1A. Scaling Across `n_vars` (Fixed Local WalkSAT Budget `max_flips = 400`, `alpha_3sat = 4.26`, `walksat_noise = 0.45`)

| `n_vars` | `C1_FoldingFunnel` | `C1_2SAT_LinearInterface` | `C1_Random3SAT_PhaseTransition` | `C1_WALL_3XOR` (Local) | `C1_WALL_3XOR` (GF(2) White-Box) |
|---:|---:|---:|---:|---:|---:|
| `32` | `1.0000` | `1.0000` | `0.6500` | `0.2000` | `1.0000` |
| `48` | `1.0000` | `1.0000` | `0.5500` | `0.0000` | `1.0000` |
| `64` | `1.0000` | `1.0000` | `0.1250` | `0.0500` | `1.0000` |
| `80` | `1.0000` | `1.0000` | `0.2500` | `0.0000` | `1.0000` |
| `100` | `1.0000` | `1.0000` | `0.0500` | `0.0000` | `1.0000` |

- **Interpretation:** Under a fixed `400`-flip local budget, both `C1_FoldingFunnel` and `C1_2SAT_LinearInterface` remain at `1.0000` from `n = 32` through `n = 100`, while Barthel quiet-planted 3-SAT transitions smoothly from `0.6500` (`n = 32`) down to `0.0500` (`n = 100`) as finite-size spin-glass basins deepen. Pure 3-XOR-SAT freezes even earlier (`0.0000` at `n >= 80`) under local search yet stays at `1.0000` under GF(2) Gaussian elimination across every scale.

### 1B. Honest Finite-Budget Wall at `n_vars = 80` (`N = 40`, Seeds `91101..91140`)

| `max_flips` | `C1_Random3SAT_PhaseTransition` (WalkSAT) | `C1_WALL_3XOR` (Local WalkSAT) |
|---:|---:|---:|
| `400` | `0.2500` | `0.0000` |
| `1000` | `0.5000` | `0.0000` |
| `4000` | `0.7500` | `0.1000` |

- **Honest Failure-Wall Note (`Rule 2`):** At finite size `n = 80`, increasing the WalkSAT flip budget by `10×` (`400 -> 4000`) raises quiet-planted 3-SAT solve rate from `0.25` to `0.75` (and 3-XOR local search from `0.00` to `0.10`). Finite-size local freezing is strictly a **budget-vs-scale** barrier; empirically separating polynomial from exponential scaling requires increasing `n` with fixed polynomial budget exponents, and no finite empirical sweep proves asymptotic `P != NP`.

### 1C. Non-XOR Separation Check (`C1_Random3SAT` vs. `C1_WALL_3XOR`)
- Casting the `m = 341` clauses of `C1_Random3SAT_PhaseTransition` (`n = 80`, `p2 = 0.34 > 0`) as odd-parity GF(2) linear equations solves **`0/40` (`0.0000`)** instances (inconsistent linear systems due to non-XOR `k = 2` clauses), whereas the exact same GF(2) solver solves **`40/40` (`1.0000`)** of `C1_WALL_3XOR`.

## 2. Suite C2 — Mixing-Depth Phase Transition (`N = 40`, Disjoint Seeds `91201..91240`, `ΔH = 0.0` Exact Throughout)

| Feistel Rounds | Bounded `256`-Probe Black-Box Break | Modular Pass-Through Inversion | `mean_max_bit_mi` (bits) | `mean_max_abs_corr` |
|---:|---:|---:|---:|---:|
| `1` | `1.0000` | `1.0000` | `0.99986` | `1.00000` |
| `2` | `0.0000` | `1.0000` | `0.02701` | `0.19119` |
| `3` | `0.0000` | `1.0000` | `0.02448` | `0.18251` |
| `4` | `0.0000` | `1.0000` | `0.02575` | `0.18722` |
| `6` | `0.0000` | `1.0000` | `0.02704` | `0.19151` |
| `8` | `0.0000` | `1.0000` | `0.02782` | `0.19473` |

- **Cryptographic Caveat (`Rule 2`):** Although single-bit input-output correlation and the `256`-query 1-round differential inverter already drop to the finite-sample noise floor (`~0.027` bits MI) by `2` rounds, classical Luby–Rackoff theory requires `>= 3` rounds for chosen-plaintext (CPA) pseudorandomness and `>= 4` rounds for chosen-ciphertext (CCA) pseudorandom permutation indistinguishability. Our pre-registered `8`-round arm sits comfortably above the Luby–Rackoff CCA threshold while preserving exact `ΔH = 0.0` bits and exact `O(R)` modular round-interface invertibility (`1.0000` at every depth).

## 3. Suite C3 — Post-Hoc Lossless Black-Box Probe-Budget Scaling (`N = 40` Disjoint Trojaned Seeds `91301..91379` Odd)

| Lossless Full-State Probes `B` | Fraction of `2^16` Domain | Empirical Black-Box Recall | Exact Hypergeometric Theory `1 - (N-B)(N-B-1)/(N(N-1))` |
|---:|---:|---:|---:|
| `64` | `0.10%` | `0.0000` (`0/40`) | `0.0020` |
| `256` | `0.39%` | `0.0000` (`0/40`) | `0.0078` |
| `512` | `0.78%` | `0.0000` (`0/40`) | `0.0156` |
| `2048` | `3.12%` | `0.0000` (`0/40`) | `0.0615` |
| `8192` | `12.50%` | `0.1250` (`5/40`) | `0.2344` |

- **Attribution:** Even when granted `100%` lossless full-state readout (zero `ProjectionAudit` readout blindness) and probing `8,192` distinct inputs (`12.5%` of the entire state space), post-hoc black-box probing detects only `5/40` (`12.5%`, vs. `23.44%` uniform-without-replacement expectation; standard error `6.7%`). By contrast, `C3_ConstructionTimeInterfaceAudit` inspects the modular seam gate list in `O(1)` seam checks, pulls back the firing mid-state through `layer1^{-1}`, and verifies a concrete behavioral counterexample `a*` with `40/40` (`100%`) sensitivity and `0/40` (`0%`) false positives.
