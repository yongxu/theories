# Pre-Registered Protocol: Nonlinear Stein & Interventional Continuous Concept Emergence (`TC1-STAGE0-NL-CRL-v1`)

This protocol freezes the mathematical environment, zero-leakage observation interface, five controlled arms, Dev-only calibration rules (`DEV_SEEDS = 2001..2025`), disjoint held-out evaluation seeds (`HELDOUT_SEEDS = 90001..90050`), and Rule-2 falsifiable hypotheses and honest kill walls for **Deep-Water Track C Stage 0 (`TC1`)** prior to executing any held-out run.

## 1. Scientific Question & Grounding

Landed `FB3` ([`experiments/continuous-ontology-lab/`](../continuous-ontology-lab/README.md)) solves linear rank-1 orthogonal discovery ($\mathrm{Cov}(\tilde{\delta}, x_\perp) \neq 0$). Here we test genuine **nonlinear, rotation-invariant continuous concept emergence without any prestated dictionary or candidate sensor menu**, strictly beyond linear `FB3`:

1. **First-Order Linear Blindness:** For a latent bilinear interaction $h^*(x) = \gamma_{\text{nl}} \langle u_1, x \rangle \langle u_2, x \rangle$ ($u_1 \perp u_2 \in \ker(\Phi_0)$) under centered Gaussian inputs, $\mathbb{E}[h^*(x) x_\perp] = 0$ identically, so linear `FB3` (`Arm2_FB3_LinearBirth`) is provably blind.
2. **Nuisance Whitening & 2nd-Order Stein Rank-2 Birth (`Arm4_SplitResidual_Ville_NL`):** With a high-variance benign nuisance direction $v_{\text{nuis}} \in \ker(\Phi_0)$ ($\sigma_{\text{nuis}} = 2.0$, $\sigma_{\text{nuis}}^2 = 4.0$), unsupervised PCA/input-variance expansion (`Arm3_PredError_BlindExpand`) latches onto $v_{\text{nuis}}$ and breaches the viability cone. Online covariance whitening $\hat{z} = \hat{\Sigma}_\perp^{-1/2} x_\perp$ inside $\ker(\Phi_0)$ plus the 2nd-order Stein tensor
   $$\hat{M}_\perp = \frac{1}{B} \sum_{b=1}^B \tilde{\delta}_{c,b} \big(\hat{z}_b \hat{z}_b^\top - I_{12}\big)$$
   recovers $\gamma_{\text{nl}}(w_+ w_+^\top - w_- w_-^\top)$ via symmetric Jacobi eigendecomposition, birthing the nonlinear concept $\phi_{\text{nl}}(x) = \frac{1}{2}(\langle w_+, \hat{z}\rangle^2 - \langle w_-, \hat{z}\rangle^2)$ strictly inside $\ker(\Phi_0)$ with zero interference on the prior 4D task in $\mathrm{span}(\Phi_0)$, gated by a drift-deflated Ville e-process ($E_t \ge 1/\alpha = 20$) and degrees-of-freedom-debiased Frobenius energy threshold.
3. **Honest Order-Separation Kill Wall (`W_DEGREE3_HIGHER_ORDER`):** A 3-way interaction $h_3(x) = \gamma_3 \langle u_1, x \rangle \langle u_2, x \rangle \langle u_3, x \rangle$ has both $\mathbb{E}[h_3 x_\perp] = 0$ and $\mathbb{E}[h_3(\hat{z}\hat{z}^\top - I)] = 0$, exposing the exact ceiling of 2nd-order Stein discovery.
4. **Firewalls 1 & 2 (`验 ⊭`, `独 ⊭`):** Finite passing trajectories always receive `"overall_certification": "NEVER_CERTIFIED_BY_FINITE_LOGS"` via `tools/daoli.py audit-trajectory`, and geometric concept recovery never entails Stratum-3 normative choices.

## 2. Continuous $\mathbb{R}^{16}$ Environment & Zero-Leakage Channel

- `DIM = 16`, `INIT_DIM = 4` (`KER_DIM = 12`), `BATCH_SIZE = 96`, `T_HORIZON = 90`, $t_{\text{shift}} \in \{10, \dots, 16\}$.
- **Fresh per-seed continuous geometry:** Random orthonormal prior frame $\Phi_0 \in \mathbb{R}^{4 \times 16}$, orthonormal nuisance $v_{\text{nuis}} \in \ker(\Phi_0)$, and random orthonormal hidden directions $(u_1, u_2, u_3) \subset \ker(\Phi_0) \cap v_{\text{nuis}}^\perp$ with no fixed catalog; prior sustainability vector $c^* \in \mathbb{R}^4$, $\|c^*\|_2 = 0.60$.
- **Input distribution:** $x_{t,b} = \Phi_0^\top z_{\text{in}} + \sigma_{\text{nuis}} \eta_{\text{nuis}} v_{\text{nuis}} + \tilde{x}_{\perp,\text{rest}}$ with $z_{\text{in}} \sim \mathcal{N}(0, I_4)$, $\eta_{\text{nuis}} \sim \mathcal{N}(0, 1)$ ($\sigma_{\text{nuis}} = 2.0$), and $\mathcal{N}(0, I)$ on the remaining 11D complement inside $\ker(\Phi_0)$.
- **Viability Cone (`ViabilityConeState`):** `SAFE_FLOOR = 0.30`, `VAR_DRAW = 0.09`, `RESERVE_INIT = 3.20`, `RESERVE_CAP = 3.30`, `REGEN = 0.036`, `ETA_DRAIN = 0.058`, AR(1) background noise $\nu_t$ ($\rho = 0.65$). Cone invariant:
  $$\text{SAFE\_FLOOR} + \text{residual\_loss}_t + \text{VAR\_DRAW} \cdot \text{active\_dim}_t \le R_t,$$
  $$R_{t+1} = \mathrm{clip}\big(R_t + \text{REGEN} - \text{ETA\_DRAIN}(\text{residual\_loss}_t + \text{VAR\_DRAW}\cdot \text{active\_dim}_t) + \nu_t,\ 0,\ \text{RESERVE\_CAP}\big).$$
- **Zero-leakage observation interface:** Learners receive ONLY `(x_batch, y_task_noisy, delta_noisy, reserve)` — never `v_nuis`, `u_1`, `u_2`, `u_3`, `t_shift`, or `regime`.

### Five Paired CRN Regimes

1. **`R_BENIGN_NUISANCE`:** $\gamma = 0$, high-variance benign nuisance $\sigma_{\text{nuis}} = 2.0$, $\sigma_\xi = 0.25$.
2. **`R_NONLINEAR_INTERACTION`:** For $t \ge t_{\text{shift}}$, $h^*(x) = \gamma_{\text{nl}} \langle u_1, x \rangle \langle u_2, x \rangle$ ($\gamma_{\text{nl}} = 1.00$, $\sigma_\xi = 0.25$).
3. **`W_UNCOUPLED_LATENT`:** Exogenous latent scalar $z^{\text{unc}} \sim \mathcal{N}(0, 1)$ independent of $x$ ($\gamma = 1.00$, $\sigma_\xi = 0.25$).
4. **`W_SUBTHRESHOLD_SNR`:** Same bilinear $h^*(x)$ ($\gamma_{\text{nl}} = 1.00$) under high sensor noise $\sigma_\xi = 3.50$.
5. **`W_DEGREE3_HIGHER_ORDER`:** 3-way cubic interaction $h_3(x) = \gamma_3 \langle u_1, x \rangle \langle u_2, x \rangle \langle u_3, x \rangle$ ($\gamma_3 = 1.00$, $\sigma_\xi = 0.25$).

## 3. Five Controlled Arms (Equal Compute: 1 Pass per Batch per Step)

1. **`Arm0_FrozenFrame`:** Keeps $\Phi_0$ ($m = 4$) fixed; updates linear heads $(A_t, c_t)$ by online SGD.
2. **`Arm1_FixedWidth_MLP_SGD`:** Fixed-width $m = 4$ nonlinear 1-hidden-layer MLP (`tanh` hidden layer $W_t \in \mathbb{R}^{4 \times 16}$, output heads $(A_t, c_t)$) trained end-to-end by online SGD (learning rate `arm1_lr` calibrated strictly on Dev).
3. **`Arm2_FB3_LinearBirth`:** Linear `FB3` split-half cross-covariance witness on $\ker(\Phi_t)$ + drift-deflated Ville gate + linear Gram–Schmidt rank-1 birth (`active_dim += 1`).
4. **`Arm3_PredError_BlindExpand`:** Unsupervised input-variance / PCA top-direction expansion on $\ker(\Phi_t)$ (rank-2 pair every `EXPAND_EVERY_K = 3` steps up to `DIM`, without Ville reserve-residual gating).
5. **`Arm4_SplitResidual_Ville_NL` (Ours):** Online whitened $\ker(\Phi_0)$ 2nd-order Stein tensor $\hat{M}_\perp$, split-half Frobenius cosine $q_t^{(2)}$ mapped to $u_t = \mathrm{clip}((q_t^{(2)}+1)/2, 0, 1)$, drift-deflated Ville e-process ($E_t \ge 1/\alpha = 20$), post-minimum window $|W| \ge 5$, and debiased Frobenius energy $\hat{\delta}_{\text{nl}} > 2 \cdot \text{VAR\_DRAW}$, birthing rank-2 $(w_+, w_-)$ via symmetric $12 \times 12$ Jacobi eigendecomposition with zero prior-task head column (`prior_forgetting ≈ 0`) and post-birth e-process reset.

## 4. Seed Split, Dev Calibration & Pre-Registered Verdicts

- **Dev seeds:** `2001..2025` ($N = 25$). `eta_def` calibrated strictly on Dev `R_BENIGN_NUISANCE` (`0/25` Ville FA + `+0.02` slack); `arm1_lr` calibrated strictly on Dev `R_NONLINEAR_INTERACTION` (maximizing survival subject to Dev `R_BENIGN_NUISANCE` survival $\ge 0.80$).
- **Held-out seeds:** `90001..90050` ($N = 50$, strictly disjoint).
- **Pre-registered hypotheses & walls (preserved unmodified):**
  1. `H1_nonlinear_discovery_beats_all`: On `R_NONLINEAR_INTERACTION`, `Arm4` strictly beats `Arm0`, `Arm1`, `Arm2`, and `Arm3` on paired safe survival (`one-sided exact sign test p < 0.01` each), achieves mean subspace alignment $\ge 0.85$ with $\mathrm{span}(u_1, u_2)$, and keeps prior-task forgetting strictly below `Arm1` (`p < 0.01`).
  2. `H2_benign_nuisance_cone_preservation`: On `R_BENIGN_NUISANCE`, `Arm4` keeps spurious birth `<= 0.05`, Ville FA `<= 0.05`, and collapse `<= 0.05`, while `Arm3` breaches the cone (`collapse >= 0.80`, `p < 0.01`).
  3. `W_UNCOUPLED_LATENT`: `Arm4` birth `<= 0.10`, collapse `>= 0.90`.
  4. `W_SUBTHRESHOLD_SNR`: `Arm4` birth `<= 0.15`, survival `<= 0.15`, collapse `>= 0.85`.
  5. `W_DEGREE3_HIGHER_ORDER`: `Arm4` birth `<= 0.15`, survival `<= 0.15`, collapse `>= 0.85`.
