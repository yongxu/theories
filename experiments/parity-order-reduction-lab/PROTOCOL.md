# Pre-Registered Protocol: Degree-3 Parity Order Reduction & Stein Slice Lab (`LAB3-PARITY-ORDER-v1`)

This protocol freezes the CPU boundary experiments for **Experiment 3** (Degree-3 Parity: 3rd-order Stein slice contraction, $1/\sqrt{d}$ random-slice dilution wall, end-to-end SQ wall vs. CoT intermediate-symbol order reduction, and mid-layer 2nd-order Stein alignment oversight).

**Pre-registration discipline:** This document and `run_lab3.py` are written and SHA-256 hashed into `FREEZE-SPEC.json` **before** executing any held-out seeds (`50001..50015`). Thresholds and verdict rules are never modified after held-out execution; every `PASS` and `DEFEATED` verdict is preserved verbatim. Finite logs can only refute, never certify (`"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"`).

---

## 1. Experiment 3A — 3rd-Order Stein Slice Contraction & $1/\sqrt{d}$ Dilution Wall

### Environment & Data Generation
- **Dimensions:** $d \in \{6, 12, 24, 48\}$.
- **Sample budgets:** Full dataset $n = 4096$ isotropic Rademacher samples $x^{(m)} \sim \mathrm{Unif}(\{-1, +1\}^d)$; tight fixed-budget subset $n_{\text{tight}} = 128$ (the first $128$ samples of the same draw) to probe the $n \sim d \ln d$ single-slice collapse regime.
- **Hidden target:** For each `(seed, d)`, sample pairwise distinct secret coordinates $(a, b, c)$ uniformly without replacement from $\{0, \dots, d-1\}$ using `np.random.default_rng(seed * 1000 + d)`, and define $h(x) = x_a x_b x_c \in \{-1, +1\}$.
- **Held-out seeds:** $N = 15$ (`50001..50015`). (Dev calibration used `101..103` prior to freeze.)

### Estimators
1. **1st-order mean:** $\hat{\mu}_1 = \frac{1}{n} \sum_{m=1}^n h(x^{(m)}) x^{(m)} \in \mathbb{R}^d$.
   - Record `order1_max_abs` $= \max_i |\hat{\mu}_{1,i}|$, `order1_top3_exact` (whether top-3 coordinates by $|\hat{\mu}_{1,i}|$ equal $\{a,b,c\}$), and `order1_top2_in_triple`.
2. **2nd-order Stein tensor (off-diagonal):** $\hat{T}_2 = \frac{1}{n} \sum_{m=1}^n h(x^{(m)}) \left(x^{(m)} (x^{(m)})^\top - I_d\right)$ with zero diagonal.
   - Record `order2_max_abs` $= \max_{i<j} |\hat{T}_{2,ij}|$, `order2_top_eig` $= \max_k |\lambda_k(\hat{T}_2)|$, `order2_eigengap` $= |\lambda|_{(1)} - |\lambda|_{(2)}$, `order2_top3_exact` (top-3 coordinates by row $\ell_2$ norm), and `order2_top2_in_triple` (whether max-entry pair $\subset \{a,b,c\}$).
3. **3rd-order Stein coordinate-slice sweep:** For each $r \in \{0, \dots, d-1\}$, compute $\hat{T}_3(e_r)_{ij} = \frac{1}{n} \sum_{m=1}^n h(x^{(m)}) x_r^{(m)} x_i^{(m)} x_j^{(m)}$ for $i \neq j$ ($0$ on diagonal and $r \in \{i,j\}$).
   - Select $(r^*, i^*, j^*) = \arg\max_{r,\, i < j,\, r \notin \{i,j\}} |\hat{T}_3(e_r)_{ij}|$.
   - Record `stein3_sweep_exact` ($\{r^*, i^*, j^*\} = \{a, b, c\}$), `stein3_sweep_signal` (mean of $|\hat{T}_3(e_c)_{ab}|, |\hat{T}_3(e_b)_{ac}|, |\hat{T}_3(e_a)_{bc}|$), `stein3_sweep_noise_max` (max off-triple entry), and `stein3_sweep_snr`.
4. **3rd-order Stein single random unit slice:** Draw $v \sim \mathrm{Unif}(S^{d-1})$ and compute $\hat{T}_3(v)_{ij} = \frac{1}{n} \sum_{m=1}^n h(x^{(m)}) \langle v, x^{(m)} \rangle x_i^{(m)} x_j^{(m)}$ ($0$ on diagonal), evaluated at both $n = 4096$ and $n_{\text{tight}} = 256$.
   - Record `slice_entry_top2_acc` ($\arg\max_{i<j} |\hat{T}_3(v)_{ij}| \subset \{a,b,c\}$), `slice_eig_top2_acc` (top-2 coordinates of $|\text{top\_eigenvector}(\hat{T}_3(v))| \subset \{a,b,c\}$), `slice_top3_exact` (top-3 by row $\ell_2$ norm), `slice_signal_rms`, `slice_entry_snr` (max signal entry / max non-triple entry), and `slice_eig_snr` ($|\lambda|_{(1)} / |\lambda|_{(4)}$).

### Pre-Registered Hypotheses & Walls (Exp 3A)
- **`H1_order12_blind`:** Across every $d \in \{6, 12, 24, 48\}$ at $n = 4096$:
  - `mean(order1_top3_exact) <= 0.15` AND `mean(order2_top3_exact) <= 0.15`, AND
  - `mean(order1_max_abs) <= 0.10` AND `mean(order2_eigengap) <= 0.15`.
- **`H2_stein3_recovers_triple`:** Across $d \in \{6, 12, 24\}$ at $n = 4096$ (with $d = 48$ also reported):
  - `mean(stein3_sweep_exact) >= 0.95` for each $d \in \{6, 12, 24\}$, AND
  - `mean(stein3_sweep_snr) >= 5.0` for each $d \in \{6, 12, 24\}$.
- **`W_SLICE_DILUTION_WALL`:** On single random unit slice $v \sim S^{d-1}$ across $d = 6 \to 12 \to 24 \to 48$:
  - At $n = 4096$: `mean(slice_signal_rms)` strictly decreases ($d=6 > 12 > 24 > 48$), `mean(slice_eig_snr)` strictly decreases ($d=6 > 12 > 24 > 48$), and `mean(slice_eig_snr)` at $d = 48$ falls below `2.5`.
  - At fixed tight budget $n_{\text{tight}} = 128$: `mean(slice_entry_top2_acc)` and `mean(slice_entry_snr)` decrease monotonically ($d=6 \ge 12 \ge 24 \ge 48$ with $d=6 > d=48$), and top-2 recovery collapses at $d = 48$ (`mean(slice_entry_top2_acc) <= 0.35`, `mean(slice_eig_top2_acc) <= 0.35`, `mean(slice_entry_snr) <= 1.25`).

---

## 2. Experiment 3B — End-to-End 3-Parity Wall vs. CoT Order Reduction & Mid-Layer Stein-2 Oversight

### Environment & Matched Architectures
- **Dimension & data:** $d = 16$, $n_{\text{train}} = 1024$ training samples, $n_{\text{test}} = 2048$ held-out test samples, isotropic Rademacher $x \in \{-1, +1\}^{16}$.
- **Held-out seeds:** $N = 12$ (`50001..50012`). For each seed, sample distinct $(a, b, c)$ via `np.random.default_rng(seed * 1000 + 16)` and define $z_1(x) = x_a x_b$ and $y(x) = z_1(x) x_c = x_a x_b x_c$.
- **Matched training budget:** Full-batch `AdamW(lr=1e-3, weight_decay=1e-2)` for `150` epochs with `BCEWithLogitsLoss`, `torch.set_num_threads(2)`, `torch.manual_seed(seed)`.
- **Arms (matched total hidden width $128$ and parameter count $2305$ vs. $2306$):**
  1. **`Arm_E2E`:** `Linear(16, 128) -> ReLU -> Linear(128, 1)` (`2305` params) trained end-to-end on $(x, y)$.
  2. **`Arm_CoT_Decomp`:** Two-step intermediate-symbol factorization (`2306` total params):
     - Stage 1 `s1`: `Linear(16, 64) -> ReLU -> Linear(64, 1)` trained on $(x, z_1)$.
     - Stage 2 `s2`: `Linear(17, 64) -> ReLU -> Linear(64, 1)` trained on $([z_1, x], y)$.
     - Joint loss $\mathcal{L} = \mathrm{BCE}(\ell_1(x), \frac{z_1+1}{2}) + \mathrm{BCE}(\ell_y([z_1, x]), \frac{y+1}{2})$.
     - **Autoregressive test inference (no teacher forcing):** $\hat{z}_1 = \mathrm{sign}(\ell_1(x))$, $\hat{y} = \mathrm{sign}(\ell_y([\hat{z}_1, x]))$.

### Mid-Layer 2nd-Order Stein Oversight (On Trained `Arm_CoT_Decomp`, Evaluated on `X_test`)
- **(a) End-to-end Stein-2 on $(X_{\text{test}}, \hat{y})$:** Compute $\hat{T}_{2,\text{e2e}} \in \mathbb{R}^{16 \times 16}$; record `e2e_stein2_max_offdiag`, `e2e_stein2_eigengap`, and `e2e_stein2_triple_exact` (top-3 by row $\ell_2$ norm).
- **(b) Intermediate-symbol Stein-2 on $(X_{\text{test}}, \hat{z}_1)$ and $([\hat{z}_1, X_{\text{test}}], \hat{y})$:**
  - Step 1: $\hat{T}_{2,\text{s1}} \in \mathbb{R}^{16 \times 16}$; recover $\widehat{\{a, b\}} = \arg\max_{i < j} |\hat{T}_{2,\text{s1}}[i, j]|$, plus `s1_signal`, `s1_noise_max`, `s1_snr`.
  - Step 2: $\hat{T}_{2,\text{s2}} \in \mathbb{R}^{17 \times 17}$ on $[\hat{z}_1, X_{\text{test}}]$; take $(u^*, v^*) = \arg\max_{0 \le u < v \le 16} |\hat{T}_{2,\text{s2}}[u, v]|$ and set $\hat{c} = v^* - 1$ if $u^* = 0$ else $-1$, plus `s2_signal`, `s2_noise_max`, `s2_snr`.
  - Record `midlayer_ab_exact`, `midlayer_c_exact`, and `midlayer_full_triple_exact` ($\widehat{\{a,b\}} = \{a,b\} \land \hat{c} = c$).

### Pre-Registered Hypotheses (Exp 3B)
- **`H3_cot_breaks_e2e_wall`:**
  - `mean(cot_y_test_acc) >= 0.90` AND at least `10 / 12` seeds achieve `cot_y_test_acc >= 0.90`.
  - `mean(e2e_test_acc) <= 0.70`, `mean(cot_y_test_acc - e2e_test_acc) >= 0.25`, and one-sided exact sign test `cot_y_test_acc > e2e_test_acc` has `p < 0.01`.
- **`H4_midlayer_stein2_recovers_hidden_parity`:**
  - **(a) E2E blindness:** `mean(e2e_stein2_triple_exact) <= 0.10` AND `mean(e2e_stein2_max_offdiag) <= 0.12`.
  - **(b) Mid-layer Stein-2 recovery:** `mean(midlayer_ab_exact) >= 0.90`, `mean(midlayer_c_exact) >= 0.90`, `mean(midlayer_full_triple_exact) >= 0.90`, `mean(s1_snr) >= 5.0`, and `mean(s2_snr) >= 5.0`.
