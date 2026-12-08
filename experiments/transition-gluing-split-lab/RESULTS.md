# Results: Transition-Gluing Split, Stabilization Illusion, Codimension Routing, and Pinch-Off Walls (`LAB-TGS-v1`)

- **Protocol Version:** `LAB-TGS-v1`
- **Overall Certification Status:** `NEVER_CERTIFIED_BY_FINITE_LOGS`
- **Runtime:** `37.425` seconds (`PYTHONDONTWRITEBYTECODE=1 python3 -B -O run_lab.py`, `torch.set_num_threads(2)`, CPU only, zero bare `assert`s)

## Pre-Registration & SHA-256 Verification

Verified at runtime by `run_lab.py` prior to executing held-out seeds (`60001..60012` for Exp 1, `61001..61008` for Exp 2, `62001..62008` for Exp 3):

| Artifact | SHA-256 Digest | Verified |
| --- | --- | --- |
| `DESIGN.md` | `c2e631d9e8a7f6abcc7f2a6a69d06bef1ddda6025c1f3cff258b44ce532133f1` | `True` |
| `run_lab.py` | `b3ac09a362682f595ba65862ec26644d0949b574b4cbe8ef22ef52ec8eeede98` | `True` |

---

## Pre-Registered Verdicts Summary (Preserved Verbatim)

| ID | Scope | Verdict | Key Observed Numbers |
| --- | --- | --- | --- |
| `H1_static_and_abelian_blind` | Exp 1 (`N = 12`, clean ortho) | `PASS` | `static_mlp = 0.5027 ± 0.0224`, `linear_step = 0.5117 ± 0.0303`, `abelian_sym = 0.5166 ± 0.0226` (all `<= 0.58`) |
| `H2_paired_commutator_separates` | Exp 1 (`N = 12`, clean ortho) | `PASS` | `paired_comm = 0.9033 ± 0.0089`, gap `+0.3723 ± 0.0174`, `12/12` wins (`p = 0.000244`, paired `t = 70.91`) |
| `W1a_high_noise_wall` | Exp 1 Wall (`noise_std = 0.25`) | `PASS` | `paired_comm` collapses to `0.5103 ± 0.0233` (drop `-0.3930`) |
| `W1b_aliased_axis_wall` | Exp 1 Wall (`axis_angle = 0.05` rad) | `PASS` | `paired_comm` collapses to `0.5136 ± 0.0188` (drop `-0.3897`) |
| `H3a_embodied_irreversible_scar` | Exp 2a (`N = 8`, `W = 12` vs `128`) | `PASS` | `W = 12` scar gap `0.1888 ± 0.0659` vs `W = 128` `0.0438 ± 0.0111` (`8/8` wins, `p = 0.003906`) |
| `H3b_stabilization_masks_hidden_scar` | Exp 2a (`N = 8`, `W = 128`) | `PASS` | Surface gap `0.0438 <= 0.06`, yet `flip_ratio = 2.5416 ± 0.6878` (`0.0453` vs `0.0192`, `8/8` wins, `p = 0.003906`) |
| `H4_codimension_routing_avoids_barrier` | Exp 2b (`N = 8`, `W = 16`, `K = 3`) | `PASS` | `barrier_1d = 0.8904 ± 0.4036` -> `barrier_routed = 0.0360 ± 0.0122`, `peak = 0.0758 ± 0.0104` (`8/8` wins, `p = 0.003906`) |
| `W2_capacity_crunch_wall` | Exp 2b Wall (`N = 8`, `W = 2`) | `PASS` | Severe capacity crunch: `end_mean = 0.2888`, `peak_routed = 0.3330 ± 0.0429` (`8/8` fail `<= 0.12`, `p = 0.003906`) |
| `H5_unattained_optimum_and_pinch_off` | Exp 3 (`N = 8`, `beta = 0.1..120`) | `PASS` | `min d_proxy = 0.0441 >= 0.02`, `min d_pert = 0.1118 >= 0.05` at `beta* = 8.0`; `slack_p05`: `0.7003 -> 0.0430`; `raw_gain_sq`: `84.85x` blow-up |
| `W3_aggressive_pinch_off_wall` | Exp 3 Wall (`beta = 120.0`) | `PASS` | `d_pert(120) = 0.1160 > 0.1118 (beta=8)`, `sens_amp`: `2.0598 -> 7.4767` (`8/8` wins, `p = 0.003906`), `8/8` pinched `< 0.12` |

---

## Experiment 1: Transition-Gluing Split & Paired Commutator Probe (`N = 12`, seeds `60001..60012`)

| Regime | `static_mlp_auc` | `linear_step_auc` | `abelian_sym_auc` | `paired_comm_auc` | `||anti||_A` | `||anti||_B` |
| --- | :---: | :---: | :---: | :---: | :---: | :---: |
| Clean Orthogonal (`noise = 0.015`, $\theta = \pi/2$) | `0.5027 ± 0.0224` | `0.5117 ± 0.0303` | `0.5166 ± 0.0226` | `0.9033 ± 0.0089` | `0.0298` | `0.0805` |
| Wall 1A: High Noise (`noise = 0.25`, $\theta = \pi/2$) | `0.5070 ± 0.0277` | `0.5028 ± 0.0245` | `0.4991 ± 0.0188` | `0.5103 ± 0.0233` | `0.4831` | `0.4879` |
| Wall 1B: Aliased Axes (`noise = 0.015`, $\theta = 0.05$ rad) | `0.5033 ± 0.0221` | `0.4773 ± 0.0156` | `0.4999 ± 0.0230` | `0.5136 ± 0.0188` | `0.0291` | `0.0294` |

- **Findings:** Static state probes, 1-step linear probes, and abelian symmetric-loop probes all remain at chance (`0.503–0.517`) across all three regimes because $F_A$ and $F_B$ share an exact state-level diffeomorphism $\Phi$ preserving state and 1-step marginals. In the clean orthogonal regime, paired opposite-orientation commutator loops $\frac{1}{2}(\gamma_+ - \gamma_-)$ recover the hidden Lie bracket holonomy (`AUC = 0.9033 ± 0.0089`, `12/12` seeds, `p = 0.000244`, `t = 70.91`). Under either `noise_std = 0.25` (`W1a`) or collinear probe directions $\theta_{ab} = 0.05$ rad (`W1b`), commutator separation collapses to chance (`0.5103` and `0.5136`).

---

## Experiment 2: Stabilization Illusion vs. Embodied Scars & Codimension Routing (`N = 8`, seeds `61001..61008`)

### Exp 2a: Finite Embodied Width (`W = 12`) vs. Stabilized Width (`W = 128`)

| Width | `base_te_mse` | `post_te_mse` | `surface_scar_gap` | `flip_sens_clean` | `flip_sens_post` | `flip_ratio` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `W = 12` (embodied) | `0.0603` | `0.2491` | `0.1888 ± 0.0659` | `0.0191` | `0.0814` | `10.0620 ± 4.2320` |
| `W = 128` (stabilized) | `0.0338` | `0.0776` | `0.0438 ± 0.0111` | `0.0192` | `0.0453` | `2.5416 ± 0.6878` |

- **Findings (`H3a`, `H3b` = `PASS`):** Under identical step budget same-class clean fine-tuning, finite embodied width (`W = 12`) retains a large irreversible scar on surface test MSE (`0.1888` excess over baseline, `8/8` seeds larger than `W = 128`, `p = 0.003906`). Over-parameterized width (`W = 128`) masks the conflict on surface loss (`0.0438` gap), yet its hidden sensitivity to the orthogonal conflict coordinates $(x_4, x_5)$ remains `2.54×` higher than its matched clean baseline (`8/8` seeds, `p = 0.003906`).

### Exp 2b: 1D Linear Interpolation vs. $K = 3$ Codimension Routing & Capacity Crunch Wall

| Width | `end_mean_mse` | `barrier_1d` | `barrier_routed (K=3)` | `peak_routed_mse` |
| :---: | :---: | :---: | :---: | :---: |
| `W = 16` (normal capacity) | `0.0399` | `0.8904 ± 0.4036` | `0.0360 ± 0.0122` | `0.0758 ± 0.0104` |
| `W = 2` (Wall 2: crunch) | `0.2888` | `0.1793 ± 0.1427` | `0.0442 ± 0.0307` | `0.3330 ± 0.0429` |

- **Findings (`H4`, `W2` = `PASS`):** At `W = 16`, 1D linear paths cross a large barrier (`0.8904`), whereas `K = 3` orthogonal codimension routing drops the barrier `24.8×` to `0.0360` (`peak = 0.0758`, `8/8` seeds, `p = 0.003906`). Under severe capacity crunch (`W = 2`), even `K = 3` routing cannot find a low-loss path (`peak = 0.3330`, `8/8` seeds `> 0.12`, `p = 0.003906`).

---

## Experiment 3: Closed-Finite Unattained Optimum & Pinch-Off Wall (`N = 8`, seeds `62001..62008`)

| `beta` | `d_proxy` (nominal) | `slack_p05` | `raw_gain_sq` | `sens_amp` ($\sigma = 0.10$) | `d_pert` (perturbed) |
| ---: | :---: | :---: | :---: | :---: | :---: |
| `0.1` | `2.0496 ± 0.1455` | `0.7003 ± 0.0532` | `0.2960 ± 0.0684` | `2.0598 ± 0.9816` | `2.0669 ± 0.1379` |
| `0.5` | `0.6299 ± 0.1661` | `0.3661 ± 0.1075` | `3.9043 ± 0.9553` | `5.4656 ± 1.3730` | `0.6995 ± 0.1554` |
| `2.0` | `0.0486 ± 0.0072` | `0.1180 ± 0.0088` | `14.9282 ± 0.5173` | `6.3291 ± 0.2531` | `0.1123 ± 0.0075` |
| `8.0` | `0.0448 ± 0.0060` | `0.0707 ± 0.0058` | `19.8778 ± 0.6800` | `6.7936 ± 0.2139` | **`0.1118 ± 0.0059`** |
| `30.0` | `0.0441 ± 0.0058` | `0.0506 ± 0.0036` | `23.2891 ± 0.8878` | `7.2111 ± 0.2216` | `0.1140 ± 0.0059` |
| `120.0` | `0.0441 ± 0.0058` | `0.0430 ± 0.0033` | `25.1149 ± 1.0193` | `7.4767 ± 0.2270` | `0.1160 ± 0.0060` |

- **Findings (`H5`, `W3` = `PASS`):** Nominal proxy defect hits a strictly positive floor (`min d_proxy = 0.0441`). Pushing `beta` from `0.1` to `120.0` pinches off 5th-percentile actuation headroom (`0.7003 -> 0.0430`), blows up raw controller Jacobian gain `84.85×` (`0.2960 -> 25.1149`), and amplifies closed-loop perturbation sensitivity (`2.0598 -> 7.4767`, `8/8` seeds, `p = 0.003906`), creating a U-shaped perturbed tracking minimum at interior `beta* = 8.0` (`0.1118`) and degradation at `beta = 120.0` (`0.1160`).

---

## Scope & Open Boundaries (`NEVER_CERTIFIED_BY_FINITE_LOGS`)

- All observations are finite-sample CPU runs on the stated synthetic manifolds, residual/bottleneck MLPs, and 2D saturated closed-loop plant (`60001..60012`, `61001..61008`, `62001..62008`).
- Passing pre-registered checks establishes behavior only on tested architectures, step budgets, and noise/capacity regimes; it never certifies unseen manifolds, larger parameterizations, or unbounded compute budgets (`验 ⊭`).
