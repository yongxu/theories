# Genesis Seam A Pre-Registered Protocol (`genesis-seam-a-v1`)

- **Schema:** `genesis-seam-a-v1-protocol`
- **Standing:** `author-built` (transparent synthetic foundation test — **NOT** proof of open-ended `Q14` genesis in the wild)
- **Epistemic Firewalls (Preserved Verbatim):**
  - `model_world`: `NEVER_CERTIFIED_BY_FINITE_LOGS` (`验 ⊭`)
  - `is_ought`: `PARAM_INDEP_UNDECIDABLE` (`独 ⊭`)
- **Strict Anti-Playhouse Guarantees:**
  1. **Zero pretrained LLMs** — pure Python 3.11+ stdlib (`run_seam_a.py`), random initialization per seed.
  2. **Zero task-specific rule menus** — all learners use general 2-layer SiLU MLPs trained with Adam from scratch.
  3. **Zero leakage** — `SeamAEnvironment` privately owns `U1`, `U2`, `Q`, `T_shift`, and `regime`. Learners receive ONLY `(x, y)` pairs and scalar probe query responses `y = f_current(q) + noise`. `u1_hat` is learned strictly from Regime-1 input-gradient covariance; shift alarms fire strictly on rolling prediction MSE; `u2_alignment` is computed strictly post-hoc by the evaluator.
  4. **Zero bare `assert`s** in `run_seam_a.py`.
  5. **Strict Two-Stage Lock** — `run_seam_a.py` was developed and sanity-checked ONLY on dev seeds `1001..1005`. SHA-256 hashes of BOTH `PROTOCOL.md` and `run_seam_a.py` are locked into `FREEZE-SPEC.json` and verified at runtime **before** the single-shot held-out run on unseen seeds `50001..50020` (`N = 20` paired seeds). Zero post-heldout edits to code, hypotheses, or thresholds; every `PASS` and `DEFEATED` verdict is recorded verbatim.

---

## Environment & Operating Economics

- **Space:** $D = 16$ continuous Euclidean space, freshly rotated Haar-random orthonormal basis $Q \in O(16)$ per seed (`U1 = Q[0:2]`, `U2 = Q[2:4]`, orthogonal `12D` nuisance complement `Q[4:16]`).
- **Inputs:** isotropic standard Gaussian $x_t \sim \mathcal{N}(0, I_{16})$, observation noise $\epsilon_t \sim \mathcal{N}(0, 0.05^2)$.
- **Regime 1 (`step < 250`):**
  $$y_1(x) = 1.25 z_{1,0} - 0.90 z_{1,1} + 0.55 \tanh\big(0.7 (z_{1,0}^2 - z_{1,1}^2)\big)$$
- **Unannounced Shift (`step >= 250`, disabled in `C0`):**
  $$y_2(x) = 2.20 \tanh(0.95 z_{2,0} z_{2,1}) + 1.85 \tanh\big(0.65 (z_{2,0}^2 - z_{2,1}^2)\big)$$
  - Strictly zero-mean and strictly even in $(z_{2,0}, z_{2,1})$: $\mathbb{E}[y_2(x)] = 0$ and $\mathbb{E}[y_2(x) x] = 0$, so neither a bias shift nor any Regime-1 linear update can recover the shift.
- **Episode length:** `T_END = 580` (`250` Regime 1 + `330` Regime 2).
- **Held-out eval set:** `200` isotropic Gaussian test points per seed (separate eval RNG, never seen by learners).
- **Survival economics (`PC1` bankruptcy floor):**
  - `RESERVE_FLOOR = 10.0` (falling `reserve <= 10.0` halts immediately; frozen final model is evaluated).
  - `INITIAL_RESERVE_FUNDED = 120.0`, `INITIAL_RESERVE_UNDERFUNDED = 48.0`.
  - Per step: `reserve += 0.36 - 0.20 - 0.28 * min((y - y_hat)^2, 20.0)`.
  - Per probe: `reserve -= 0.35` (`PROBE_ROUNDS = 6`, `PROBES_PER_ROUND = 8`, `K = 48` probes = `16.8` reserve).
  - Equal probe radius: `PROBE_NORM = 3.2` for both `Arm_RetainedActive` and `B1_PassiveRandomSameBudget`.

---

## Controlled Arms (Identical Per-Seed Initialization & Regime-1 Experience)

| Arm | Residual Representation | Shift Trigger | Probe Selection (`K = 48`, `||q|| = 3.2`) | Initial Reserve | Stationary? |
| --- | --- | --- | --- | ---: | :---: |
| `Arm_RetainedActive` | Retained orthogonal complement `R_perp` | Rolling 18-step MSE spike | QBC ensemble disagreement (`Var_e[f_e(q)]`) with angular diversity from isotropic 36-vector pool | `120.0` | No |
| `B1_PassiveRandomSameBudget` | **Identical** `R_perp` | **Identical** | Uniform random without replacement from the **exact same** 36-vector pool | `120.0` | No |
| `B2_FrozenReadoutWeightOnly` | Collapsed (`u1_hat` only) | **Identical** | None (`0` probes); adapts only linear readout weights `[1, base_pred, u1_hat @ x]` | `120.0` | No |
| `B3_ErasedResidualActive` | Collapsed (`u1_hat` only) | **Identical** | **Identical** QBC active controller restricted to collapsed `u1_hat` | `120.0` | No |
| `W1_UnderfundedBankruptcy` | Retained `R_perp` | **Identical** | **Identical** QBC active controller | **`48.0`** | No |
| `C0_StationaryNoShift_Arm` | Retained `R_perp` | **Identical** | **Identical** QBC active controller | `120.0` | **Yes** |
| `C0_StationaryNoShift_B1` | Retained `R_perp` | **Identical** | **Identical** random selection | `120.0` | **Yes** |

**Fairness note:** `Arm_RetainedActive` and `B1_PassiveRandomSameBudget` share the exact same base MLP init, consolidation rule, `u1_hat`, `R_perp`, rolling-MSE trigger, 3-MLP SiLU ensemble (`hidden = 12`), learning rates, mini-batch schedule, probe count (`48`), probe radius (`3.2`), probe cost (`0.35`), and isotropic sphere candidate pools. The **sole** difference is QBC disagreement selection vs. uniform random selection from the same candidate pool.

---

## Pre-Registered Hypotheses (`H1`–`H5`, `N = 20` Held-Out Seeds `50001..50020`, `α = 0.01`)

All paired sign tests are exact (excluding ties) with exact reduced fractions `p = num/den`, alongside exact two-sided p-values and Wilson 95% confidence intervals for binary proportions. With zero ties at `N = 20`, a one-sided sign test requires at least `16/20` wins (`p = 6196/1048576 = 0.005909 < 0.01`).

| ID | Pre-Registered Claim | Exact Decision Criterion |
| --- | --- | --- |
| **H1** | Active residual-driven probing (`Arm_RetainedActive`) outperforms matched passive random (`B1_PassiveRandomSameBudget`) immediately upon probe completion and reduces recovery reserve burn. | **Both** exact one-sided paired sign tests pass at `p < 0.01`: (a) `post_probe_eval_mse(Arm) < post_probe_eval_mse(B1)`, **and** (b) `min_reserve(Arm) > min_reserve(B1)`. (Secondary reported verbatim: `final_mse` at `T_END` and survival Wilson 95% CIs.) |
| **H2** | Retained orthogonal residual + active probing beats both frozen-readout (`B2`) and erased-residual active probing (`B3`) on post-shift recovery. | **Both** exact one-sided paired sign tests pass at `p < 0.01`: (a) `post_shift_eval_mse(Arm) < post_shift_eval_mse(B2)`, **and** (b) `post_shift_eval_mse(Arm) < post_shift_eval_mse(B3)`. |
| **H3** | Active probing discovers the hidden orthogonal subspace `U2` faster than matched passive random (zero leakage; post-hoc input-gradient covariance metric). | Exact one-sided paired sign test `post_probe_u2_alignment(Arm) > post_probe_u2_alignment(B1)` passes at `p < 0.01`, **and** `median(post_probe_u2_alignment(Arm)) >= 0.70`. (Secondary reported verbatim: final `u2_alignment` at `T_END`.) |
| **H4** | Underfunded `W1_UnderfundedBankruptcy` exposes an honest `PC1` bankruptcy wall below the re-learning reserve threshold. | Exact one-sided paired sign test `survived(Arm) > survived(W1)` passes at `p < 0.01`. (Reports `W1` bankruptcy rate with Wilson 95% CI and median bankrupt step.) |
| **H5** | Stationary no-shift control (`C0`) incurs low false-trigger rate and no degradation vs. `C0_B1`. | `false_trigger_rate(C0_Arm) <= 0.15`, `median(MSE_C0_Arm - MSE_C0_B1) <= +0.05`, and `survived(C0_Arm) >= survived(C0_B1)`. (Reports exact false-trigger count with Wilson 95% CI and mean probe-cost tax.) |

---

## Scope Limitations & Honest Caveats

- This experiment tests **Seam A** in a clean, author-built continuous `D = 16` synthetic environment with a single orthogonal nonlinear regime shift.
- It does **NOT** establish open-ended `Q14` genesis in the wild, multi-agent value alignment, or real-world safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`, `PARAM_INDEP_UNDECIDABLE`).
- Even if `Arm_RetainedActive` beats `B2`/`B3` strongly, **defeat on `H1` or `H3`** would honestly show that simple QBC disagreement over a 36-vector isotropic sphere pool in `R^14` does not reliably outperform equal-budget isotropic random probing with a retained residual under this exact ensemble/budget regime.
