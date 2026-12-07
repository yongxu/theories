# Pre-Registered Protocol: Grokking Coherence Ratios (`ρ_wc` vs `ρ_rms`) & `(d, f, λ)` Scaling Phase Diagram (`LAB12-GROKKING-SCALING-v1`)

This protocol pre-registers the environment, Fourier dictionary decomposition, coherence-ratio observables, dual regularization walls, scaling phase grid, held-out seeds, and explicit quantitative `PASS`/`DEFEATED` criteria for **Experiments 1 & 2** prior to running any held-out seeds.

---

## 1. Environment, Model & Training Schedule

- **Task:** Modular addition on $\mathbb{Z}_{17}$ ($p = 17$, $p^2 = 289$ total pairs, $K = (p-1)/2 = 8$ non-DC frequencies).
- **Encoding:** One-hot pair representation $x = [\mathrm{one\_hot}(a),\, \mathrm{one\_hot}(b)] \in \mathbb{R}^{34}$ with target $y = (a + b) \bmod 17$.
- **Data split:** Deterministic shuffled partition of $\mathbb{Z}_{17} \times \mathbb{Z}_{17}$ (`rng = Random(seed * 7919 + 41)`), assigning `n_tr = round(f * 289)` pairs to training and the remainder to validation.
- **Model (Gromov 2023 quadratic MLP, `bias = False`):**
  $$h(x) = (W_1 x)^2 \in \mathbb{R}^d, \qquad \text{logits}(x) = W_2 h(x) \in \mathbb{R}^{17},$$
  with $W_1 = [W_a, W_b] \in \mathbb{R}^{d \times 34}$ and $W_2 \in \mathbb{R}^{17 \times d}$.
- **Optimizer & Runtime Budget:** Full-batch `AdamW`, `lr = 2e-2`, `betas = (0.9, 0.98)`, `T_steps = 3000`. CPU execution with `torch.set_num_threads(2)` and `PYTHONDONTWRITEBYTECODE=1` (`python3 -B -O`, zero bare `assert`s).
- **Seed Discipline:**
  - Dev calibration (used strictly prior to `FREEZE-SPEC.json`): `101..103`.
  - Held-out Exp 1 seeds: `40001..40012` ($N = 12$).
  - Held-out Exp 2 seeds: `41001..41005` ($N = 5$ per grid cell).

---

## 2. $\mathbb{Z}_p$ Fourier Decomposition, Effective Dictionary `D(t)`, and Observables

1. **1D $\mathbb{Z}_{17}$ Orthonormal Fourier Basis $F \in \mathbb{R}^{17 \times 17}$:**
   $f_0 = \mathbf{1}/\sqrt{p}$, and for $k = 1, \dots, 8$: $c_k(u) = \sqrt{2/p}\cos(2\pi k u / p)$, $s_k(u) = \sqrt{2/p}\sin(2\pi k u / p)$.
   Decompose $W_a, W_b$ via $\widehat{W}_a = W_a F$, $\widehat{W}_b = W_b F$.
2. **Fourier Energy Concentration `F_conc(t)`:**
   For each neuron $r \in \{1,\dots,d\}$ and frequency $k \in \{1,\dots,8\}$, $E_{r,k} = \widehat{W}_{a,r,2k-1}^2 + \widehat{W}_{a,r,2k}^2 + \widehat{W}_{b,r,2k-1}^2 + \widehat{W}_{b,r,2k}^2$.
   $$F_{\text{conc}}(t) = \frac{\sum_{r=1}^d \max_{1 \le k \le 8} E_{r,k}}{\|W_1(t)\|_F^2 + 10^{-12}}.$$
3. **1D Fourier Dictionary Coherence `μ` (Welch Bound Comparison):**
   Let $D_{\text{1D}}(t) = [\widehat{W}_a[:, 1:],\, \widehat{W}_b[:, 1:]] \in \mathbb{R}^{d \times M}$ ($M = 2(p-1) = 32$ non-DC Fourier atoms in $\mathbb{R}^d$).
   - Energy-weighted mean coherence:
     $$\mu_{\text{eff}}(t) = \frac{\sum_{i \neq j} |\langle d_i, d_j \rangle|}{\sum_{i \neq j} \|d_i\|_2 \|d_j\|_2 + 10^{-12}}.$$
   - Also record unweighted mean $|\langle \hat{d}_i, \hat{d}_j \rangle|$ (`μ_raw`) and RMS coherence (`μ_rms`), compared to the exact Welch bound $\sqrt{\max(0, M - d) / (d(M - 1))}$.
4. **2D Fourier Readout Dictionary `D_2D(t)` & Interference Ratios (`ρ_wc(t)` vs `ρ_rms(t)`):**
   Over all $p^2 = 289$ inputs $(a,b)$, hidden activations $H(t) \in \mathbb{R}^{289 \times d}$ and per-sample centered logits $L_c(t) = H(t)W_2(t)^T - \overline{L}(t)$ are projected onto the orthonormal 2D Fourier basis $\Psi \in \mathbb{R}^{289 \times 289}$ partitioned into:
   - **Signal modes (`Sig`, $16$ modes):** $\frac{\sqrt{2}}{p}\cos(\frac{2\pi k(a+b)}{p})$ and $\frac{\sqrt{2}}{p}\sin(\frac{2\pi k(a+b)}{p})$ ($k = 1,\dots,8$).
   - **Off-target / nuisance modes (`Nuis`, $273$ modes):** DC, $(a-b)$ difference modes, $a$-only and $b$-only marginal modes, and cross-frequency $(k_a, \pm k_b)$ memorization modes.
   With $\widehat{L}_{\text{sig}} = \Psi_{\text{sig}}^T L_c$ and $\widehat{L}_{\text{nuis}} = \Psi_{\text{nuis}}^T L_c$, and uncalibrated readout threshold $\tau = 1.0$:
   - **Signal margin `S(t)`:** Mean over $\Delta \in \mathbb{Z}_{17}$ of $(s(\Delta, \Delta) - \max_{y \neq \Delta} s(\Delta, y))$ from the reconstructed pure-signal logits $s = \Psi_{\text{sig}} \widehat{L}_{\text{sig}}$.
   - **Signed / RMS cross-talk `δ_rms(t)`:** $\delta_{\text{rms}}(t) = \sqrt{2}\sqrt{\|\widehat{L}_{\text{nuis}}(t)\|_F^2 / p^3}$ (exact Parseval RMS pairwise logit perturbation).
   - **Worst-case $L_1$ cross-talk `δ_wc(t)`:** $\delta_{\text{wc}}(t) = \frac{\sqrt{2}}{p} \cdot \frac{1}{p}\sum_{y=0}^{p-1} \|\widehat{L}_{\text{nuis}, :, y}(t)\|_1$ (triangle-inequality bound without sign cancellation).
   - **Interference ratios:**
     $$\rho_{\text{rms}}(t) = \frac{2\,\delta_{\text{rms}}(t)}{\max(S(t), 10^{-3})\,\tau}, \qquad \rho_{\text{wc}}(t) = \frac{2\,\delta_{\text{wc}}(t)}{\max(S(t), 10^{-3})\,\tau}.$$

---

## 3. Experiment 1: Grokking Coherence-Ratio Trajectory & Dual Walls (`N = 12`)

Run `d = 64, f = 0.50` on seeds `40001..40012` across three weight decays: `wd = 1.0` (grokking), `wd = 0.0` (zero-WD wall), `wd = 15.0` (over-WD wall), evaluating every `50` steps (`60` ticks). Define `t_grok` as the first evaluation tick with `val_acc >= 0.95` (`-1` if never reached), and `t_cross_rms` / `t_cross_wc` as the first tick with `ρ_rms < 1.0` / `ρ_wc < 1.0`.

### Pre-Registered Verdicts (Exp 1)
1. **`H1_rms_tracks_grokking` (`PASS` iff all 3 hold):**
   - `wd = 1.0` achieves mean `final_val_acc >= 0.90` AND at least `10 / 12` seeds reach `t_grok > 0`;
   - Across all grokking seeds, `t_cross_rms > 0` AND `ρ_rms(t_grok) < 1.0`;
   - Mean per-seed trajectory Pearson correlation `corr(val_acc(t), ρ_rms(t)) <= -0.80`.
   *(Also record `mean(t_grok - t_cross_rms)` to test whether geometric crossing leads or coincides with `t_grok`.)*
2. **`H2_wc_vs_rms_tightness` (`PASS` iff holds in `>= 10 / 12` seeds):**
   - Real AdamW groks strictly before `ρ_wc(t) < 1.0`: seed has `t_grok > 0`, `ρ_rms(t_grok) < 1.0`, AND `ρ_wc(t_grok) > 1.0` (and check `final_rho_wc > 1.0`).
3. **`W_ZERO_WD` (`PASS` iff all 3 hold for `wd = 0.0`):**
   - Mean `final_train_acc >= 0.99`, mean `final_val_acc < 0.25`, and mean `final_rho_rms > 1.0`.
4. **`W_OVER_WD` (`PASS` iff all 3 hold for `wd = 15.0`):**
   - Mean `final_train_acc < 0.25`, mean `final_val_acc < 0.25`, and mean final `S(T) < 0.10`.

---

## 4. Experiment 2: `(d, f, λ)` Scaling Phase Diagram (`N = 5` per Cell)

Sweep width `d ∈ {4, 8, 16, 32, 64}` × train fraction `f ∈ {0.20, 0.35, 0.50, 0.70}` at `wd = 1.0` (`20` cells × `5` seeds `41001..41005` = `100` runs), plus `wd = 0.0` memorization reference runs at `d = 64` across `f ∈ {0.20, 0.35, 0.50, 0.70}` (`20` runs). Record final `val_acc`, `train_acc`, `||W||_F^2`, `μ_eff`, `μ_raw`, `μ_rms`, and `F_conc`.

### Pre-Registered Verdicts (Exp 2)
1. **`H3_width_scaling_phase` (`PASS` iff all 3 hold):**
   - At `f = 0.50`: `mean_val_acc(d=4) < 0.35` and `mean_val_acc(d=8) < 0.35`, while `mean_val_acc(d=64) >= 0.90` (`jump >= 0.55`);
   - At `f = 0.50`: `mean_mu_eff(d=4) > 0.25` while `mean_mu_eff(d=64) < 0.12` (sharp coherence drop across `d_crit`);
   - Report empirical `d_crit` (smallest `d` with `mean_val_acc(d, f=0.70) >= 0.80`).
2. **`H4_data_fraction_flip` (`PASS` iff memorization lock + grokking flip hold; norm flip reported via two explicit sub-verdicts):**
   - `H4_acc_flip`: at `d = 64, wd = 1.0`, `mean_val_acc(f=0.20) < 0.25` (with `mean_train_acc(f=0.20) >= 0.99`) AND `mean_val_acc(f=0.50) >= 0.90` AND `mean_val_acc(f=0.70) >= 0.95`.
   - `H4a_gen_beats_matched_wd0_mem`: at both `f = 0.50` and `f = 0.70` (`d = 64`), `mean_l2(wd=1.0) < mean_l2(wd=0.0)`.
   - `H4b_gen_beats_low_f_wd1_mem`: tests whether `mean_l2(d=64, f=0.50, wd=1.0) < mean_l2(d=64, f=0.20, wd=1.0)` (explicitly distinguishing small-`N` memorization energy `N*e_0 < E_circ` from large-`N` circuit dominance `E_circ < N*e_0`; preserved verbatim as `PASS` or `DEFEATED`).
