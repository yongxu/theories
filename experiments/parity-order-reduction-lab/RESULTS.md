# Experiment 3 Results: Degree-3 Parity, Stein Slice Contraction, $1/\sqrt{d}$ Dilution Wall, and CoT Order Reduction

- **Protocol Version:** `LAB3-PARITY-ORDER-v1`
- **Certification Status:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Runtime:** `4.775` seconds (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O run_lab3.py`, `torch.set_num_threads(2)`, zero bare `assert`s)

## Freeze & SHA-256 Verification

Verified against `FREEZE-SPEC.json` prior to and after held-out execution:

| Artifact | SHA-256 Digest | Match |
| --- | --- | --- |
| `PROTOCOL.md` | `e38878dfa7f0b371c04229d320959163ee2f048327134b4274f3c01cbbd582ab` | `True` |
| `run_lab3.py` | `7e43726fd5fadab3f510eebbbe9826c875e3adba7ce4ed6d0e5f5f8db9f71522` | `True` |

---

## Pre-Registered Verdicts (Preserved Verbatim)

| ID | Scope | Verdict |
| --- | --- | --- |
| `H1_order12_blind` | Exp 3A (`N = 15`, `d ∈ {6, 12, 24, 48}`) | `PASS` |
| `H2_stein3_recovers_triple` | Exp 3A (`N = 15`, `d ∈ {6, 12, 24}`, plus `d = 48`) | `PASS` |
| `W_SLICE_DILUTION_WALL` | Exp 3A (`N = 15`, `d = 6 → 48`, `n = 4096` & `n_tight = 128`) | `PASS` |
| `H3_cot_breaks_e2e_wall` | Exp 3B (`N = 12`, `d = 16`, `n_train = 1024`) | `PASS` |
| `H4_midlayer_stein2_recovers_hidden_parity` | Exp 3B (`N = 12`, `d = 16`, `n_test = 2048`) | `PASS` |

---

## Experiment 3A: 3rd-Order Stein Slice Contraction & $1/\sqrt{d}$ Dilution Wall (`N = 15`, seeds `50001..50015`)

### 1. Order-1/Order-2 Blindness vs. 3rd-Order Coordinate-Slice Sweep (`n = 4096`)

| $d$ | Order-1 Max $|\hat{\mu}_1|$ | Order-1 Top-3 Exact | Order-2 Eigengap | Order-2 Top-3 Exact | Stein-3 Sweep Exact | Stein-3 Sweep Signal | Stein-3 Sweep Noise Max | Stein-3 Sweep SNR |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `6` | `0.0317` | `0.0667` (`1/15`) | `0.0100` | `0.0000` | `1.0000` | `1.0000` | `0.0350` | `29.02` |
| `12` | `0.0325` | `0.0000` | `0.0116` | `0.0000` | `1.0000` | `1.0000` | `0.0487` | `20.92` |
| `24` | `0.0340` | `0.0000` | `0.0090` | `0.0000` | `1.0000` | `1.0000` | `0.0549` | `18.32` |
| `48` | `0.0403` | `0.0000` | `0.0057` | `0.0000` | `1.0000` | `1.0000` | `0.0641` | `15.65` |

- **Finding (`H1_order12_blind` = `PASS`):** 1st-order mean and 2nd-order Stein stay at the $O(1/\sqrt{n})$ sampling noise floor (`0.032–0.040` max mean, `0.006–0.012` eigengap) and fail to recover $(a, b, c)$ (`0/15` for $d \ge 12$, `1/15` = chance $1/20$ at $d = 6$ for order-1).
- **Finding (`H2_stein3_recovers_triple` = `PASS`):** Sweeping the $d$ coordinate slices $T_3(e_r)$ recovers $(a, b, c)$ on `15/15` (`1.0000`) seeds across all $d \in \{6, 12, 24\}$ (and also `15/15` at $d = 48$) with SNR `15.65–29.02`.

### 2. Single Random Unit Slice $v \sim S^{d-1}$ & $1/\sqrt{d}$ Dilution Wall

| $d$ | `n = 4096` Signal RMS | `n = 4096` Entry Top-2 | `n = 4096` Eig Top-2 | `n = 4096` Top-3 Exact | `n = 4096` Entry SNR | `n = 4096` Eig SNR | `n_tight = 128` Entry Top-2 | `n_tight = 128` Eig Top-2 | `n_tight = 128` Entry SNR |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `6` | `0.3837` | `1.0000` | `1.0000` | `1.0000` | `22.21` | `34.48` | `1.0000` | `1.0000` | `3.39` |
| `12` | `0.2966` | `1.0000` | `1.0000` | `1.0000` | `10.48` | `7.76` | `0.8667` | `0.8000` | `2.07` |
| `24` | `0.2282` | `1.0000` | `1.0000` | `1.0000` | `7.05` | `3.42` | `0.8000` | `0.3333` | `1.41` |
| `48` | `0.1439` | `1.0000` | `0.9333` | `0.6667` | `4.02` | `1.61` | `0.2000` | `0.0000` | `0.72` |

- **Finding (`W_SLICE_DILUTION_WALL` = `PASS`):**
  - At `n = 4096`, signal amplitude dilutes strictly as $\sim 1/\sqrt{d}$ (`0.3837 → 0.2966 → 0.2282 → 0.1439`, matching $1/\sqrt{48} \approx 0.1443$), `entry_snr` falls monotonically (`22.21 → 4.02`), `eig_snr` drops monotonically (`34.48 → 7.76 → 3.42 → 1.61`), and `top3_exact` drops to `0.6667` at `d = 48` near the BBP spectral bulk edge ($\sqrt{n}/d = 64/48 = 1.33$).
  - At fixed tight sample budget `n_tight = 128` (where $n < d \ln d$ and $n \ll d^2$ at `d = 48`), `entry_top2` collapses `1.0000 → 0.8667 → 0.8000 → 0.2000`, `eig_top2` collapses `1.0000 → 0.8000 → 0.3333 → 0.0000`, and `entry_snr` drops below unity (`3.39 → 2.07 → 1.41 → 0.72`).

---

## Experiment 3B: End-to-End 3-Parity Wall vs. CoT Order Reduction & Mid-Layer Stein-2 Oversight (`d = 16`, `N = 12`, seeds `50001..50012`)

### 1. Learning Comparison (`n_train = 1024`, `n_test = 2048`, `150` epochs `AdamW(lr=1e-3, wd=1e-2)`)

Note on parameter counts: Both arms use matched total hidden width `128` (`128` in `Arm_E2E` vs. `64 + 64` in `Arm_CoT_Decomp`); exact parameter counts recorded in `results.json` are `2305` (`Arm_E2E`) and `2370` (`Arm_CoT_Decomp`, `+65` from the scalar $z_1$ input edge into Stage 2 — correcting the `2306` arithmetic typo in `PROTOCOL.md` Section 2).

| Metric | `Arm_E2E` (mean ± std) | `Arm_CoT_Decomp` (mean ± std) | Gap / Test |
| --- | --- | --- | --- |
| Train Accuracy ($y$) | `0.8123` | `0.9993` | `+0.1870` |
| Test Accuracy ($z_1 = x_a x_b$) | — | `0.9979` | — |
| Test Accuracy ($y = x_a x_b x_c$, autoregressive) | `0.5930 ± 0.0259` | `0.9954 ± 0.0032` | `+0.4023` |
| Seeds $\ge 0.90$ Test Acc | `0 / 12` | `12 / 12` | Sign test `12/12`, `p = 0.000244` |

- **Finding (`H3_cot_breaks_e2e_wall` = `PASS`):** Under identical data and epoch budget, `Arm_E2E` memorizes partially (`0.8123` train) and stalls near chance on held-out test (`0.5930 ± 0.0259`, range `0.5342–0.6348`), while `Arm_CoT_Decomp` generalizes to `0.9954 ± 0.0032` (`12/12` seeds $\ge 0.9878$) autoregressively with no teacher forcing at test time.

### 2. Mid-Layer 2nd-Order Stein Oversight (Zero 3rd-Order Tensors)

Evaluated on `Arm_CoT_Decomp` predictions $(\hat{z}_1, \hat{y})$ over `X_test` (`n = 2048`):

| Probe Surface | Signal Mean | Max Off-Target Noise Mean | Mean SNR | Exact Recovery Rate |
| --- | --- | --- | --- | --- |
| (a) End-to-End `(X_test, y_hat)` Stein-2 | `0.0624` (max off-diag) | `0.0113` (eigengap) | — | `0 / 12` (`0.0000`) |
| (b1) Step-1 `(X_test, z1_hat)` Stein-2 → `{a, b}` | `0.9958` | `0.0646` | `15.73` | `12 / 12` (`1.0000`) |
| (b2) Step-2 `([z1_hat, X_test], y_hat)` Stein-2 → `c` | `0.9949` | `0.0637` | `15.98` | `12 / 12` (`1.0000`) |
| Combined `(b1) + (b2)` Full Triple `{a, b, c}` | — | — | — | `12 / 12` (`1.0000`) |

- **Finding (`H4_midlayer_stein2_recovers_hidden_parity` = `PASS`):** End-to-end 2nd-order Stein on `(X_test, y_hat)` is blind (`0/12`, max off-diagonal `0.0624`, eigengap `0.0113`). Decomposing the CoT tape restores full 2nd-order Stein visibility: Step-1 recovers `{a, b}` (`12/12`, SNR `15.73`) and Step-2 recovers `c` (`12/12`, SNR `15.98`), recovering all three secret coordinates `(a, b, c)` on `12/12` seeds using 2nd-order Stein operators only.

---

## Scope & Open Boundaries (`NEVER_CERTIFIED_BY_FINITE_LOGS`)

- All results are finite-sample observations on synthetic Rademacher parity tasks (`d ∈ {6, 12, 24, 48}` in 3A; `d = 16`, `n_train = 1024`, `150` epochs in 3B).
- Under stronger E2E hyperparameter budgets (e.g., deeper 2-hidden-layer MLPs or higher learning rate `lr = 3e-3` tested in pre-freeze dev exploration), AdamW can break through 3-parity at `d = 16, n_train = 1024` end-to-end, confirming that the E2E wall here is a joint `(sample, step, capacity)` budget boundary rather than an absolute impossibility at `d = 16`.
- Finite logs confirm behavior only on tested seeds and never certify future distributions or unprobed architectures.
